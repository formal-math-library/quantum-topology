import Canon.Lemmas.LanglandsSpectral.HK.SquareRootHom

/-!
# Maps of square roots along thickenings

Let `2` be invertible and let `P` be a square root of a line. A map from `P` to the reduction of a
square root along a thickening of square zero lifts in exactly one way over each lift of the map of
the points underneath: the gerbe of square roots is etale.

* `SatakeTheory.CoarseFunctor.Presentation.existsUnique_root_lift`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsStatement LanglandsSpectral TensorProduct

namespace SatakeTheory.CoarseFunctor.Presentation

/-- Two semilinear maps out of an invertible module, one of which spans, differ by a number. -/
theorem exists_forall_eq_smul {R S M N : Type u} [CommRing R] [CommRing S] {σ : R →+* S}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] [Module.Invertible R M]
    [Module.Invertible S N] {f f' : M →+ N} (hf : ∀ r x, f (r • x) = σ r • f x)
    (hspan : Submodule.span S (Set.range f) = ⊤) (hf' : ∀ r x, f' (r • x) = σ r • f' x) :
    ∃ u : S, ∀ x, f' x = u • f x := by
  obtain ⟨g, ⟨hg, hgf⟩, -⟩ := existsUnique_semilinear_factor (τ := RingHom.id S) f hf hspan f' hf'
  obtain ⟨u, hu⟩ := (Module.Invertible.toModuleEnd_bijective S N).2 { g with map_smul' := hg }
  exact ⟨u, fun x ↦ (hgf x).symm.trans (LinearMap.congr_fun hu (f x)).symm⟩

/-- Semilinear maps over a surjection whose image spans are onto. -/
theorem surjective_of_span_range {R S M N : Type*} [CommRing R] [CommRing S] {σ : R →+* S}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] (hσ : Function.Surjective σ)
    {f : M →+ N} (hf : ∀ r x, f (r • x) = σ r • f x)
    (hspan : Submodule.span S (Set.range f) = ⊤) : Function.Surjective f := by
  have : RingHomSurjective σ := ⟨hσ⟩
  let F : M →ₛₗ[σ] N := { f with map_smul' := hf }
  exact LinearMap.range_eq_top.1 (top_unique (hspan ▸ Submodule.span_le.2 fun _ h ↦ h) :
    LinearMap.range F = ⊤)

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {L : StackLine X}

/-- The maps out of a square root with a generator. -/
theorem exists_hom_of_square_eq {P Q : SquareRootPoint L} {δ : P.root}
    (hδ : Submodule.span (X.p.obj P.point) {δ} = ⊤) (f : P.point ⟶ Q.point) {ε : Q.root}
    (h : Q.square ε ε = L.map f (P.square δ δ)) : ∃ g : P ⟶ Q, g.point = f ∧ g.root δ = ε := by
  obtain ⟨g, ⟨hg, hgδ⟩, -⟩ := existsUnique_semilinear_factor (σ := RingHom.id (X.p.obj P.point))
    (τ := (X.p.map f).hom.toRingHom) (LinearMap.toSpanSingleton _ P.root δ).toAddMonoidHom
    (fun r x ↦ map_smul (LinearMap.toSpanSingleton _ P.root δ) r x)
    (top_unique (hδ ▸ Submodule.span_mono (Set.singleton_subset_iff.2 ⟨1, one_smul _ δ⟩)))
    ((LinearMap.toSpanSingleton _ Q.root ε).toAddMonoidHom.comp
      (X.p.map f).hom.toRingHom.toAddMonoidHom)
    (fun r x ↦ by
      change (X.p.map f).hom (r * x) • ε = (X.p.map f).hom r • (X.p.map f).hom x • ε
      rw [map_mul, mul_smul])
  have hr : ∀ r : X.p.obj P.point, g (r • δ) = (X.p.map f).hom r • ε := hgδ
  have hone : g δ = ε := by simpa using hr 1
  obtain ⟨m, hm, rfl⟩ := exists_squareRootPoint_hom f g hg fun x y ↦ by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (hδ ▸ Submodule.mem_top (x := x))
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 (hδ ▸ Submodule.mem_top (x := y))
    rw [hr, hr, LinearMap.map_smul₂, (P.square δ).map_smul, L.map_smul, L.map_smul, ← h,
      LinearMap.map_smul₂, (Q.square ε).map_smul]
  exact ⟨m, hm, hone⟩

/-- Maps out of a square root are determined on a generator. -/
theorem root_hom_ext {P Q : SquareRootPoint L} {δ : P.root}
    (hδ : Submodule.span (X.p.obj P.point) {δ} = ⊤) {g g' : P ⟶ Q} (h : g.point = g'.point)
    (hg : g.root δ = g'.root δ) : g = g' := by
  refine SquareRootPoint.Hom.ext h (AddMonoidHom.ext fun x ↦ ?_)
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (hδ ▸ Submodule.mem_top (x := x))
  rw [g.root_smul, g'.root_smul, h, hg]

/-- Numbers are determined by their products with the images of the squares of a root. -/
theorem eq_of_forall_smul_square {P : SquareRootPoint L} {b : X.obj} (f : P.point ⟶ b)
    {u v : X.p.obj b} (h : ∀ x y, u • L.map f (P.square x y) = v • L.map f (P.square x y)) :
    u = v := by
  refine FaithfulSMul.eq_of_smul_eq_smul (α := L.module b) fun z ↦ ?_
  have hz : z ∈ Submodule.span (X.p.obj b) (Set.range (L.map f)) :=
    L.span_range_map f ▸ Submodule.mem_top
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨w, rfl⟩ := hz
    obtain ⟨t, rfl⟩ := P.square_surjective w
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => exact h x y
    | add s t hs ht => rw [map_add, map_add, smul_add, smul_add, hs, ht]
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add, smul_add, hx, hy]
  | smul a x _ hx => rw [smul_comm, hx, smul_comm]

/-- **The gerbe of square roots is etale**: maps out of a square root lift in exactly one way along
thickenings of square zero, over each lift of the map of points. -/
theorem existsUnique_root_lift (h2 : IsUnit (2 : k)) {P Q Q₀ : SquareRootPoint L} (p : Q ⟶ Q₀)
    (hs : Function.Surjective (X.p.map p.point).hom)
    (hz : ∀ x y, (X.p.map p.point).hom x = 0 → (X.p.map p.point).hom y = 0 → x * y = 0)
    (f : P.point ⟶ Q.point) (g₀ : P ⟶ Q₀) (h : f ≫ p.point = g₀.point) :
    ∃! g : P ⟶ Q, g.point = f ∧ g ≫ p = g₀ := by
  obtain ⟨c, hc⟩ := (map_ofNat (algebraMap k (X.p.obj Q.point)) 2 ▸
    h2.map (algebraMap k (X.p.obj Q.point))).exists_right_inv
  refine existsUnique_of_exists_of_unique ?_ fun g g' ⟨hg, hgp⟩ ⟨hg', hgp'⟩ ↦ ?_
  · obtain ⟨n, y, ξ, hy⟩ := exists_invertible_coordinates (R := X.p.obj P.point) (M := P.root)
    choose m hm using fun i ↦ surjective_of_span_range (σ := (X.p.map p.point).hom.toRingHom) hs
      p.root_smul p.span_range_root (g₀.root (y i))
    let β : P.root →+ Q.root :=
      { toFun := fun x ↦ ∑ i, (X.p.map f).hom (ξ i x) • m i
        map_zero' := by simp
        map_add' := fun x y ↦ by simp [add_smul, Finset.sum_add_distrib] }
    have hβ (r) (x) : β (r • x) = (X.p.map f).hom r • β x := by
      simp [β, Finset.smul_sum, mul_smul]
    have hpβ (x) : p.root (β x) = g₀.root x := by
      conv_rhs => rw [← sum_apply_smul_eq hy x]
      simp only [β, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum, p.root_smul, hm, g₀.root_smul,
        ← h, Functor.map_comp]
      rfl
    let F : P.root ⊗[X.p.obj P.point] P.root →+ L.module Q.point := TensorProduct.liftAddHom
      { toFun := fun x ↦ (Q.square (β x)).toAddMonoidHom.comp β
        map_zero' := by ext; simp
        map_add' := fun x y ↦ by ext; simp }
      fun r x y ↦ by simp [hβ]
    have hF (r) (t) : F (r • t) = (X.p.map f).hom r • F t := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => exact (congrArg F (smul_tmul' r x y)).trans (by simp [F, hβ])
      | add s t hs ht => rw [smul_add, map_add, map_add, smul_add, hs, ht]
    obtain ⟨u, hu⟩ := exists_forall_eq_smul (σ := (X.p.map f).hom.toRingHom)
      (f := (L.map f).comp (TensorProduct.lift P.square).toAddMonoidHom) (f' := F)
      (fun r x ↦ by simp [L.map_smul]) (top_unique (L.span_range_map f ▸ Submodule.span_mono (by
        rintro _ ⟨z, rfl⟩
        obtain ⟨t, rfl⟩ := P.square_surjective z
        exact ⟨t, rfl⟩))) hF
    have hu' (x y) : Q.square (β x) (β y) = u • L.map f (P.square x y) := hu (x ⊗ₜ y)
    have hu₁ : (X.p.map p.point).hom (u - 1) = 0 := by
      rw [map_sub, map_one, sub_eq_zero]
      refine eq_of_forall_smul_square g₀.point fun x y ↦ ?_
      rw [one_smul, ← h, L.map_comp, ← L.map_smul, ← hu', p.map_square, hpβ, hpβ, ← g₀.map_square,
        ← h, L.map_comp]
    have hu₂ : (1 - c * (u - 1)) * ((1 - c * (u - 1)) * u) = 1 := by
      linear_combination (c * c * u - 2 * c) * hz _ _ hu₁ hu₁ - (u - 1) * hc
    obtain ⟨g, hg, hgβ⟩ := exists_squareRootPoint_hom (P := P) (Q := Q) f
      ((DistribSMul.toAddMonoidHom _ (1 - c * (u - 1))).comp β)
      (fun r x ↦ by simp [hβ, smul_smul, mul_comm]) fun x y ↦ by simp [hu', smul_smul, hu₂]
    refine ⟨g, hg, SquareRootPoint.Hom.ext ((congrArg (· ≫ p.point) hg).trans h)
      (AddMonoidHom.ext fun x ↦ ?_)⟩
    rw [SquareRootPoint.comp_root, hgβ]
    refine (p.root_smul _ _).trans ?_
    rw [map_sub, map_mul, hu₁, mul_zero, map_one, sub_zero, one_smul, hpβ]
  · subst hg
    obtain ⟨w, hw⟩ := exists_forall_eq_smul g.root_smul g.span_range_root
      fun r x ↦ hg' ▸ g'.root_smul r x
    have hw₁ : (X.p.map p.point).hom (w - 1) = 0 := by
      rw [map_sub, map_one, sub_eq_zero]
      refine eq_of_forall_smul_square g₀.point fun x y ↦ ?_
      have e {g : P ⟶ Q} (h : g ≫ p = g₀) : p.root (g.root x) = g₀.root x := h ▸ rfl
      have e : g₀.root x = (X.p.map p.point).hom w • g₀.root x := by
        rw [← e hgp, ← p.root_smul, ← hw, e hgp', e hgp]
      rw [one_smul, g₀.map_square, ← LinearMap.map_smul₂, ← e]
    have hw₂ : w * w = 1 := eq_of_forall_smul_square g.point fun x y ↦ by
      rw [one_smul, mul_smul, g.map_square, ← map_smul, ← LinearMap.map_smul₂, ← hw, ← hw,
        ← g'.map_square, hg', g.map_square]
    have hw₃ : w = 1 := by linear_combination c * hw₂ - c * hz _ _ hw₁ hw₁ - (w - 1) * hc
    exact SquareRootPoint.Hom.ext hg'.symm (AddMonoidHom.ext fun x ↦ by rw [hw, hw₃, one_smul])

end SatakeTheory.CoarseFunctor.Presentation

end
