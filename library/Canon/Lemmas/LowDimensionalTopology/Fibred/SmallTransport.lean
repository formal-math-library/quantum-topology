/-
Small vertices carried by isomorphisms, and the reflections of a Moebius vertex.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.SmallMembers
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.AllMirrors

/-!
# Small vertices under isomorphisms

An isomorphism carries small vertices to small vertices.  At a Moebius vertex every odd involution
lies in the end and is conjugate to one reflection, and the even elements that commute with it
form a cyclic group, so never the group of a closed surface.

## Main results

* `LowDimensionalTopology.Fibred.IsKleinVertex.map`, `LowDimensionalTopology.Fibred.IsMirroredCusp.map`,
  `LowDimensionalTopology.Fibred.IsMoebiusVertex.map`.
* `LowDimensionalTopology.Fibred.IsMoebiusVertex.parity_eq_of_actsBy`,
  `LowDimensionalTopology.Fibred.IsMoebiusVertex.hasAllMirrors_of_end`,
  `LowDimensionalTopology.Fibred.IsMoebiusVertex.hasMirrorPlaces`.
-/

open DihedralGroup LowDimensionalTopology.GraphSystems Multiplicative

namespace LowDimensionalTopology.Fibred

variable {G H : Type*} [Group G] [Group H]

/-- The image of a lattice basis. -/
theorem IsLatticeBasis.map {E : Subgroup G} {x y : G} (h : IsLatticeBasis E x y) (e : G ≃* H) :
    IsLatticeBasis (E.map e.toMonoidHom) (e x) (e y) where
  commute := h.commute.map e
  mem_iff z := by
    obtain ⟨z, rfl⟩ := e.surjective z
    simp only [Subgroup.mem_map_equiv, e.symm_apply_apply, h.mem_iff, ← map_zpow, ← map_mul,
      e.injective.eq_iff]
  eq_zero m n hmn := h.eq_zero m n <| by
    rwa [← map_zpow, ← map_zpow, ← map_mul, MulEquiv.map_eq_one_iff] at hmn

/-- The image of a Klein vertex. -/
theorem IsKleinVertex.map {E : Subgroup G} {a t : G} (h : IsKleinVertex E a t) (e : G ≃* H) :
    IsKleinVertex (E.map e.toMonoidHom) (e a) (e t) where
  index_eq := (Subgroup.index_map_equiv E e).trans h.index_eq
  basis := by simpa only [map_mul] using h.basis.map e
  not_mem := by simpa [Subgroup.mem_map_equiv] using h.not_mem
  conj := by rw [← map_inv, ← map_mul, ← map_mul, h.conj, map_inv]

/-- The image of a mirrored cusp. -/
theorem IsMirroredCusp.map {E : Subgroup G} {r : G} (h : IsMirroredCusp E r) (e : G ≃* H) :
    IsMirroredCusp (E.map e.toMonoidHom) (e r) where
  index_eq := (Subgroup.index_map_equiv E e).trans h.index_eq
  not_mem := by simpa [Subgroup.mem_map_equiv] using h.not_mem
  sq_eq_one := by rw [← map_mul, h.sq_eq_one, map_one]
  commute x hx := by
    obtain ⟨x, hx', rfl⟩ := Subgroup.mem_map.1 hx
    exact (h.commute x hx').map e
  eq_one_of_sq x hx hxx := by
    obtain ⟨x, hx', rfl⟩ := Subgroup.mem_map.1 hx
    simp only [MulEquiv.coe_toMonoidHom, ← map_mul, MulEquiv.map_eq_one_iff] at hxx ⊢
    exact h.eq_one_of_sq x hx' hxx

/-- The image of a Moebius vertex. -/
theorem IsMoebiusVertex.map {ι : AnnulusEnd →* G} {g : G} (h : IsMoebiusVertex ι g) (e : G ≃* H) :
    IsMoebiusVertex (e.toMonoidHom.comp ι) (e g) where
  injective := e.injective.comp h.injective
  index_eq := by
    rw [MonoidHom.range_comp]
    exact (Subgroup.index_map_equiv ι.range e).trans h.index_eq
  not_mem := by
    rw [MonoidHom.range_comp, Subgroup.mem_map_equiv, e.symm_apply_apply]
    exact h.not_mem
  sq_eq := by rw [← map_mul, h.sq_eq]; rfl
  conj y := by
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← map_inv, ← map_mul, ← map_mul, h.conj]
    rfl

/-- A cyclic group is not that of a closed surface of positive genus. -/
theorem isEmpty_equiv_surface_of_zpowers {x : G} {n : ℕ} (hn : 0 < n) :
    IsEmpty (↥(Subgroup.zpowers x) ≃* PresentedGroup {Port.SurfaceWord.orientableWord n}) :=
  ⟨fun ψ => by
    let F : Fin n × Fin 2 → Multiplicative (ZMod 2 × ZMod 2) := fun p =>
      if p.2 = 0 then ofAdd (1, 0) else ofAdd (0, 1)
    have hrel : ∀ r ∈ ({Port.SurfaceWord.orientableWord n} : Set (FreeGroup (Fin n × Fin 2))),
        FreeGroup.lift F r = 1 := by
      rintro r rfl
      rw [Port.SurfaceWord.orientableWord, map_list_prod]
      refine List.prod_eq_one fun y hy => ?_
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hw
      rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
      exact Commute.all _ _
    let f := PresentedGroup.toGroup hrel
    have hsq : ∀ a : Multiplicative (ZMod 2 × ZMod 2), a * a = 1 := by decide
    have hval : ∀ p, f (PresentedGroup.of p) = 1 ∨ f (PresentedGroup.of p) =
        f (ψ ⟨x, Subgroup.mem_zpowers x⟩) := fun p => by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (ψ.symm (PresentedGroup.of p)).2
      have e : ψ.symm (PresentedGroup.of p) = (⟨x, Subgroup.mem_zpowers x⟩ : _) ^ k :=
        Subtype.ext hk.symm
      rw [← ψ.apply_symm_apply (PresentedGroup.of p), e, map_zpow, map_zpow]
      rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact Or.inl (by rw [← two_mul, zpow_mul, zpow_two, hsq, one_zpow])
      · exact Or.inr (by rw [zpow_add_one, zpow_mul, zpow_two, hsq, one_zpow, one_mul])
    have key : ∀ (a b t : Multiplicative (ZMod 2 × ZMod 2)), a = ofAdd (1, 0) → b = ofAdd (0, 1) →
        (a = 1 ∨ a = t) → (b = 1 ∨ b = t) → False := by decide
    exact key _ _ _ (PresentedGroup.toGroup.of hrel) (PresentedGroup.toGroup.of hrel)
      (hval (⟨0, hn⟩, 0)) (hval (⟨0, hn⟩, 1))⟩

namespace IsMoebiusVertex

variable {ι : AnnulusEnd →* G} {g : G}

/-- The involutions of a Moebius vertex lie in the end. -/
theorem mem_range_of_sq (h : IsMoebiusVertex ι g) {x : G} (hx : x * x = 1) : x ∈ ι.range := by
  by_contra hm
  obtain ⟨y, hy⟩ := mul_inv_mem_of_index_two h.index_eq h.not_mem hm
  have hxy : x = ι y * g := by rw [hy, inv_mul_cancel_right]
  have e : ι (y * annulusMap 1 (-1) y * (ofAdd 1, 1)) = ι 1 := by
    rw [map_one ι, ← hx, hxy, map_mul, map_mul, ← h.conj, ← h.sq_eq]
    group
  have e' := congrArg (fun v : AnnulusEnd => toAdd v.1) (h.injective e)
  simp only [Prod.fst_mul, annulusMap_apply, Units.val_one, zpow_one, Prod.fst_one, toAdd_mul,
    toAdd_ofAdd, toAdd_one] at e'
  omega

/-- An odd involution of a Moebius vertex is conjugate to the first reflection of the end. -/
theorem isConj_of_sq (h : IsMoebiusVertex ι g) {A : Type*} [Group A] {p : G →* A} {x : G}
    (hx : x * x = 1) (hodd : p x ≠ 1) : IsConj x (ι (1, sr 0)) := by
  obtain ⟨⟨t, y⟩, rfl⟩ := h.mem_range_of_sq hx
  have e : ι ((t, y) * (t, y)) = ι 1 := by rw [map_mul, hx, map_one]
  have ht : t = 1 := by
    have := congrArg (fun v : AnnulusEnd => toAdd v.1) (h.injective e)
    simp only [Prod.fst_mul, toAdd_mul, Prod.fst_one, toAdd_one] at this
    exact toAdd.injective (by rw [toAdd_one]; omega)
  subst ht
  rcases y with i | i
  · have h2 := congrArg Prod.snd (h.injective e)
    simp only [Prod.snd_mul, r_mul_r, Prod.snd_one, one_def, DihedralGroup.r.injEq] at h2
    simp only [ZMod] at h2 i
    obtain rfl : i = 0 := by omega
    refine absurd ?_ hodd
    exact (congrArg p (map_one ι)).trans (map_one p)
  · obtain ⟨k, hk, hik⟩ := exists_isConj_sr i
    obtain ⟨c, hc⟩ := isConj_iff.1 hik
    refine IsConj.trans (b := ι (1, sr (k : ZMod 0))) (isConj_iff.2 ⟨ι (1, c), ?_⟩) ?_
    · rw [← map_inv, ← map_mul, ← map_mul]
      exact congrArg ι (Prod.ext (by simp) hc)
    · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · rw [Nat.cast_zero]
      · simpa using (by simpa [pairMap] using h.isConj_reflection (-1) :
          IsConj (ι (1, sr 0)) (ι (1, sr 1))).symm

/-- **An action of Moebius vertices carries the element outside the end to one of the same
parity.** -/
theorem parity_eq_of_actsBy (h : IsMoebiusVertex ι g) {G' : Type*} [Group G']
    {ι' : AnnulusEnd →* G'} {g' : G'} (h' : IsMoebiusVertex ι' g')
    {p : G' →* Multiplicative (ZMod 2)} (hodd : ∀ i, p (ι' (1, sr i)) ≠ 1) {ψ : G ≃* G'}
    {s d : ℤˣ} {x : G'} (hψ : ∀ y, ψ (ι y) = x * ι' (annulusMap s d y) * x⁻¹) :
    p (ψ g) = p g' := by
  have hsq : ∀ a : Multiplicative (ZMod 2), a * a = 1 := by decide
  have hodd2 : ∀ a b : Multiplicative (ZMod 2), a ≠ 1 → b ≠ 1 → a * b = 1 := by decide
  have hout : x⁻¹ * ψ g * x ∉ ι'.range := fun ⟨y, hy⟩ => h.not_mem ⟨annulusMap s d y,
    ψ.injective (by rw [hψ, annulusMap_annulusMap, Int.units_mul_self, Int.units_mul_self,
      annulusMap_one, MonoidHom.id_apply, hy]; group)⟩
  obtain ⟨⟨t, y⟩, hy⟩ := mul_inv_mem_of_index_two h'.index_eq h'.not_mem hout
  have e : ι' ((t, y) * annulusMap 1 (-1) (t, y) * (ofAdd 1, 1)) =
      ι' (annulusMap s d (ofAdd 1, 1)) := by
    rw [map_mul, map_mul, ← h'.conj, hy, ← h'.sq_eq]
    calc _ = x⁻¹ * (ψ g * ψ g) * x := by group
      _ = x⁻¹ * ψ (ι (ofAdd 1, 1)) * x := by rw [← map_mul, h.sq_eq]
      _ = _ := by rw [hψ]; group
  have e' := congrArg Prod.snd (h'.injective e)
  simp only [Prod.snd_mul, annulusMap_apply, map_one, mul_one] at e'
  have hy1 : p (ι' (t, y)) = 1 := by
    rw [show ((t, y) : AnnulusEnd) = (ofAdd 1, 1) ^ t.toAdd * (1, y) by
      ext <;> simp [← ofAdd_zsmul], map_mul, map_mul, map_zpow, map_zpow, ← h'.sq_eq, map_mul,
      hsq, one_zpow, one_mul]
    rcases y with i | i
    · rw [show ((1, r i) : AnnulusEnd) = (1, sr 0) * (1, sr i) by simp, map_mul, map_mul]
      exact hodd2 _ _ (hodd 0) (hodd i)
    · exfalso
      simp [pairMap] at e'
      rw [one_def, DihedralGroup.r.injEq] at e'
      simp only [ZMod] at *
      omega
  calc p (ψ g) = p (x⁻¹ * ψ g * x) := by
        rw [map_mul, map_mul, map_inv, mul_comm _ (p x), mul_inv_cancel_left]
    _ = p (ι' (t, y) * g') := by rw [hy, inv_mul_cancel_right]
    _ = p g' := by rw [map_mul, hy1, one_mul]

universe u

variable {G : Type u} [Group G] {ι : AnnulusEnd →* G} {g : G} {X : MarkedVertex G} {e : ℕ}

/-- **A Moebius vertex has all mirrors**, the reflections lying in its end. -/
theorem hasAllMirrors_of_end (h : IsMoebiusVertex ι g) (he : e ∈ X.ends) (hm : X.mark e = .inr ι) :
    HasAllMirrors X := fun x hx hodd =>
  Or.inr ⟨e, he, by rw [hm]; rfl, ι (1, sr 0), by rw [hm]; exact ⟨_, rfl⟩,
    h.isConj_of_sq hx hodd⟩

/-- **No reflection of a Moebius vertex is centralised by a surface.** -/
theorem hasMirrorPlaces (h : IsMoebiusVertex ι g) (hc : X.parity (ι (ofAdd 1, 1)) = 1)
    (hr : X.parity (ι (1, sr 0)) ≠ 1) : HasMirrorPlaces X := by
  intro x hx hodd n hn hiso
  exfalso
  obtain ⟨u, hu⟩ := isConj_iff.1 (h.isConj_of_sq hx hodd)
  obtain ⟨ψ⟩ := hiso
  refine (isEmpty_equiv_surface_of_zpowers (x := ι (ofAdd 1, 1)) hn).false
    (((MulEquiv.subgroupCongr (h.centralizer_inf_ker hc hr)).symm.trans ?_).trans ψ)
  refine (((MulAut.conj u).subgroupMap _).trans (MulEquiv.subgroupCongr ?_)).symm
  ext y
  rw [show ((MulAut.conj u : G ≃* G) : G →* G) = (MulAut.conj u).toMonoidHom from rfl,
    Subgroup.mem_map_equiv, MulAut.conj_symm_apply, ← hu, Subgroup.mem_inf, Subgroup.mem_inf,
    Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff,
    MonoidHom.mem_ker, MonoidHom.mem_ker, map_mul, map_mul, map_inv, mul_comm _ (X.parity y),
    inv_mul_cancel_right]
  refine and_congr_left' ⟨fun h1 => ?_, fun h1 => ?_⟩
  · calc y * (u * x * u⁻¹) = u * (u⁻¹ * y * u * x) * u⁻¹ := by group
      _ = u * (x * (u⁻¹ * y * u)) * u⁻¹ := by rw [h1]
      _ = u * x * u⁻¹ * y := by group
  · calc u⁻¹ * y * u * x = u⁻¹ * (y * (u * x * u⁻¹)) * u := by group
      _ = u⁻¹ * (u * x * u⁻¹ * y) * u := by rw [h1]
      _ = x * (u⁻¹ * y * u) := by group

end IsMoebiusVertex

end LowDimensionalTopology.Fibred
