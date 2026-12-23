/-
The extension of a surface group read in the punctured surface is the universal central extension.
-/
import Canon.Lemmas.Surface.PuncturedExtensionCovers

/-!
# The universal central extension of a surface group

A central extension of the fundamental group of a closed oriented surface of positive genus is
universal if it maps to every central extension, over the fundamental group, and all these maps
agree on the kernel.  The universal ones are exactly those isomorphic to
`Surface.PuncturedExtension`.

## Main result

* `Surface.PuncturedExtension.exists_mulEquiv_iff_isUniversal`.
-/

open FlatConnection Surface.PunctureMarking
open Function (Surjective)

universe u v

namespace Surface.PuncturedExtension

/-- The central generator is a product of commutators. -/
theorem centre_mem_commutator (g : ℕ) :
    SurfaceGroupExtension.centre g ∈ commutator (SurfaceGroupExtension g) := by
  rw [← Abelianization.ker_of, MonoidHom.mem_ker, ← freeToExtension_word, ← congr_surfaceRelator,
    surfaceRelator, map_list_prod, map_list_prod, map_list_prod]
  refine List.prod_eq_one fun x hx => ?_
  simp only [List.map_ofFn, List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  simp only [Function.comp_apply, map_mul, map_inv]
  rw [mul_comm (Abelianization.of _), mul_inv_cancel_right, mul_inv_cancel]

/-- The kernel of the projection to the surface group lies in the commutator subgroup. -/
theorem ker_toSurfaceGroup_le_commutator (g : ℕ) :
    (SurfaceGroupExtension.toSurfaceGroup g).ker ≤ commutator (SurfaceGroupExtension g) := by
  let π := QuotientGroup.mk' (commutator (SurfaceGroupExtension g))
  have hrel : ∀ r ∈ ({FreeGroup.mk (surfaceWord g)} : Set (FreeGroup (Fin g × Fin 2))),
      FreeGroup.lift (fun x => π (PresentedGroup.of (some x))) r = 1 := by
    rintro r rfl
    have h : FreeGroup.lift (fun x => π (PresentedGroup.of (some x))) =
        π.comp (freeToExtension g) :=
      FreeGroup.ext_hom _ _ fun x => by simp [freeToExtension]
    rw [h, MonoidHom.comp_apply, freeToExtension_word]
    exact (QuotientGroup.eq_one_iff _).2 (centre_mem_commutator g)
  have h : (PresentedGroup.toGroup hrel).comp (SurfaceGroupExtension.toSurfaceGroup g) = π := by
    refine PresentedGroup.ext fun o => ?_
    rcases o with - | x
    · simp only [MonoidHom.comp_apply, SurfaceGroupExtension.toSurfaceGroup,
        PresentedGroup.toGroup.of, Option.elim_none, map_one]
      exact ((QuotientGroup.eq_one_iff _).2 (centre_mem_commutator g)).symm
    · simp [SurfaceGroupExtension.toSurfaceGroup]
  intro x hx
  rw [← QuotientGroup.eq_one_iff]
  exact ((DFunLike.congr_fun h x).symm.trans (by
    rw [MonoidHom.comp_apply, MonoidHom.mem_ker.1 hx, map_one]))

/-- The extension with generators and relations maps to every central extension of the surface
group, over the surface group. -/
theorem exists_comp_eq_toSurfaceGroup (g : ℕ) {H : Type v} [Group H]
    (r : H →* PresentedGroup {FreeGroup.mk (surfaceWord g)}) (hr : Surjective r)
    (hc : r.ker ≤ Subgroup.center H) :
    ∃ f : SurfaceGroupExtension g →* H, r.comp f = SurfaceGroupExtension.toSurfaceGroup g := by
  choose s hs using fun x : Fin g × Fin 2 => hr (PresentedGroup.of x)
  have hrs : r.comp (FreeGroup.lift s) = PresentedGroup.mk {FreeGroup.mk (surfaceWord g)} :=
    FreeGroup.ext_hom _ _ fun x => by
      simp only [MonoidHom.coe_comp, Function.comp_apply, FreeGroup.lift_apply_of, hs]
      rfl
  obtain ⟨z, hz⟩ : ∃ z, z = FreeGroup.lift s (FreeGroup.mk (surfaceWord g)) := ⟨_, rfl⟩
  have hrz : r z = 1 := by
    rw [hz, ← MonoidHom.comp_apply, hrs]
    exact PresentedGroup.one_of_mem (Set.mem_singleton _)
  have hrel : ∀ w ∈ surfaceExtensionRels g,
      FreeGroup.lift (fun o : Option (Fin g × Fin 2) => o.elim z s) w = 1 := by
    rintro w (rfl | ⟨x, rfl⟩)
    · have h : (FreeGroup.lift fun o : Option (Fin g × Fin 2) => o.elim z s).comp
          (FreeGroup.map some) = FreeGroup.lift s := FreeGroup.ext_hom _ _ fun x => by simp
      rw [map_mul, ← MonoidHom.comp_apply, h, ← hz, map_inv, FreeGroup.lift_apply_of]
      exact mul_inv_cancel z
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Option.elim_none, Option.elim_some]
      rw [← Subgroup.mem_center_iff.1 (hc hrz) (s x), mul_inv_cancel_right, mul_inv_cancel]
  refine ⟨PresentedGroup.toGroup hrel, PresentedGroup.ext fun o => ?_⟩
  rcases o with - | x
  · simp [SurfaceGroupExtension.toSurfaceGroup, hrz]
  · simp [SurfaceGroupExtension.toSurfaceGroup, hs]

/-- Two maps to a central extension over the same group agree on commutators. -/
theorem eq_of_mem_commutator {E H Q : Type*} [Group E] [Group H] [Group Q] {r : H →* Q}
    (hc : r.ker ≤ Subgroup.center H) {h h' : E →* H} (e : r.comp h = r.comp h') {x : E}
    (hx : x ∈ commutator E) : h x = h' x := by
  have hmem (y : E) : ∃ z ∈ Subgroup.center H, h' y = h y * z :=
    ⟨(h y)⁻¹ * h' y, hc <| by
      rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
      exact DFunLike.congr_fun e y, by group⟩
  suffices commutator E ≤ h.eqLocus h' from this hx
  refine Subgroup.commutator_le.2 fun a _ b _ => ?_
  obtain ⟨z, hz, ha⟩ := hmem a
  obtain ⟨w, hw, hb⟩ := hmem b
  rw [Subgroup.mem_center_iff] at hz hw
  change h _ = h' _
  have hconj {c : H} (hc : ∀ y, y * c = c * y) (y : H) : c * y * c⁻¹ = y := by
    rw [← hc, mul_inv_cancel_right]
  rw [map_commutatorElement, map_commutatorElement, ha, hb, commutatorElement_def,
    commutatorElement_def]
  calc h a * h b * (h a)⁻¹ * (h b)⁻¹ = h a * h b * (w * (h a)⁻¹ * w⁻¹) * (h b)⁻¹ := by rw [hconj hw]
    _ = h a * (h b * w) * (h a)⁻¹ * (h b * w)⁻¹ := by group
    _ = h a * (z * (h b * w) * z⁻¹) * (h a)⁻¹ * (h b * w)⁻¹ := by rw [hconj hz]
    _ = _ := by group

/-- An endomorphism over the quotient that is the identity on the kernel is bijective. -/
theorem bijective_of_comp_eq {E Q : Type*} [Group E] [Group Q] {f : E →* Q} {φ : E →* E}
    (hφ : f.comp φ = f) (h : ∀ x ∈ f.ker, φ x = x) : Function.Bijective φ := by
  have hf (y : E) : f (φ y) = f y := DFunLike.congr_fun hφ y
  refine ⟨(injective_iff_map_eq_one φ).2 fun x hx => ?_, fun y => ⟨y * ((φ y)⁻¹ * y), ?_⟩⟩
  · rw [← h x (by rw [MonoidHom.mem_ker, ← hf, hx, map_one]), hx]
  · rw [map_mul, h ((φ y)⁻¹ * y) (by rw [MonoidHom.mem_ker, map_mul, map_inv, hf, inv_mul_cancel]),
      mul_inv_cancel_left]

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {g : ℕ}

/-- **The universal central extension of the fundamental group.**  Let `S` be a closed oriented
surface of positive genus and `f : E → π₁(S, q)` a central extension.  Then `E` is isomorphic to
the extension read in the punctured surface, over `π₁(S, q)`, exactly when `f` is universal: `E`
maps to every central extension `r : H → π₁(S, q)`, over `π₁(S, q)`, and any two such maps agree on
the kernel of `f`. -/
theorem exists_mulEquiv_iff_isUniversal (hg : 0 < g) (hS : IsOfType S g 0 0) (p : S)
    (q : ({p}ᶜ : Set S)) {E : Type u} [Group E] (f : E →* FundamentalGroup.Concat S (q : S))
    (hf : Surjective f) (hc : f.ker ≤ Subgroup.center E) :
    (∃ e : PuncturedExtension p q ≃* E, ∀ γ : FundamentalGroup.Concat ({p}ᶜ : Set S) q,
        f (e (QuotientGroup.mk γ)) = FundamentalGroup.Concat.map (inclusion p) rfl γ) ↔
      ∀ (H : Type u) [Group H] (r : H →* FundamentalGroup.Concat S (q : S)), Surjective r →
        r.ker ≤ Subgroup.center H → (∃ h : E →* H, r.comp h = f) ∧
          ∀ h h' : E →* H, r.comp h = f → r.comp h' = f → ∀ x ∈ f.ker, h x = h' x := by
  obtain ⟨μ, m, hμ⟩ := exists_liesOver hg hS p q
  -- the projection of the extension
  let π : PuncturedExtension p q →* FundamentalGroup.Concat S (q : S) :=
    (m.symm.toMonoidHom.comp (SurfaceGroupExtension.toSurfaceGroup g)).comp μ.toMonoidHom
  have hπ (γ : FundamentalGroup.Concat ({p}ᶜ : Set S) q) :
      π (QuotientGroup.mk γ) = FundamentalGroup.Concat.map (inclusion p) rfl γ :=
    (congrArg m.symm (hμ γ)).trans (m.symm_apply_apply _)
  have hπf (e : PuncturedExtension p q →* E) :
      (∀ γ : FundamentalGroup.Concat ({p}ᶜ : Set S) q,
        f (e (QuotientGroup.mk γ)) = FundamentalGroup.Concat.map (inclusion p) rfl γ) ↔
      f.comp e = π := by
    refine ⟨fun h => QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun γ => (h γ).trans (hπ γ).symm),
      fun h γ => (DFunLike.congr_fun h _).trans (hπ γ)⟩
  have hlift {H : Type u} [Group H] (r : H →* FundamentalGroup.Concat S (q : S))
      (hr : Surjective r) (hrc : r.ker ≤ Subgroup.center H) :
      ∃ h : PuncturedExtension p q →* H, r.comp h = π := by
    obtain ⟨k, hk⟩ := exists_comp_eq_toSurfaceGroup g (m.toMonoidHom.comp r)
      (m.surjective.comp hr) fun x hx => hrc <| m.injective <| by
        rw [map_one]
        exact hx
    refine ⟨k.comp μ.toMonoidHom, MonoidHom.ext fun x => m.injective ?_⟩
    exact (DFunLike.congr_fun hk (μ x)).trans (m.apply_symm_apply _).symm
  have heq {H : Type u} [Group H] {r : H →* FundamentalGroup.Concat S (q : S)}
      (hrc : r.ker ≤ Subgroup.center H) {h h' : PuncturedExtension p q →* H}
      (e : r.comp h = π) (e' : r.comp h' = π) {x : PuncturedExtension p q} (hx : π x = 1) :
      h x = h' x := by
    have hμx : μ x ∈ commutator (SurfaceGroupExtension g) :=
      ker_toSurfaceGroup_le_commutator g (m.symm.injective (hx.trans (map_one _).symm))
    have := eq_of_mem_commutator hrc (h := h.comp μ.symm.toMonoidHom)
      (h' := h'.comp μ.symm.toMonoidHom)
      (MonoidHom.ext fun y => DFunLike.congr_fun (e.trans e'.symm) (μ.symm y)) hμx
    simpa using this
  constructor
  · rintro ⟨e, he⟩ H _ r hr hrc
    replace he := (hπf e.toMonoidHom).1 he
    have hfe (x : E) : π (e.symm x) = f x := by
      rw [← he]
      exact congrArg f (e.apply_symm_apply x)
    obtain ⟨h, hh⟩ := hlift r hr hrc
    refine ⟨⟨h.comp e.symm.toMonoidHom, MonoidHom.ext fun x =>
      (DFunLike.congr_fun hh (e.symm x)).trans (hfe x)⟩, fun k k' hk hk' x hx => ?_⟩
    have := heq hrc (h := k.comp e.toMonoidHom) (h' := k'.comp e.toMonoidHom)
      (by rw [← MonoidHom.comp_assoc, hk, he]) (by rw [← MonoidHom.comp_assoc, hk', he])
      ((hfe x).trans hx)
    simpa using this
  · intro huniv
    have hs : Surjective (SurfaceGroupExtension.toSurfaceGroup g) := by
      rw [← MonoidHom.range_eq_top, eq_top_iff, ← PresentedGroup.closure_range_of,
        Subgroup.closure_le]
      rintro _ ⟨x, rfl⟩
      exact ⟨PresentedGroup.of (some x), by simp [SurfaceGroupExtension.toSurfaceGroup]⟩
    have hπs : Surjective π := m.symm.surjective.comp (hs.comp μ.surjective)
    have hπc : π.ker ≤ Subgroup.center (PuncturedExtension p q) := fun x hx => by
      have hμx := ker_toSurfaceGroup_le_center g
        (m.symm.injective ((MonoidHom.mem_ker.1 hx).trans (map_one _).symm) : μ x ∈ _)
      refine Subgroup.mem_center_iff.2 fun y => μ.injective ?_
      rw [map_mul, map_mul, Subgroup.mem_center_iff.1 hμx]
    obtain ⟨⟨h, hh⟩, -⟩ := huniv _ π hπs hπc
    obtain ⟨k, hk⟩ := hlift f hf hc
    have hkh : Function.Bijective (k.comp h) := bijective_of_comp_eq
      (by rw [← MonoidHom.comp_assoc, hk, hh])
      ((huniv _ f hf hc).2 _ (MonoidHom.id E) (by rw [← MonoidHom.comp_assoc, hk, hh]) rfl)
    have hhk : Function.Bijective (h.comp k) := bijective_of_comp_eq
      (by rw [← MonoidHom.comp_assoc, hh, hk]) fun x hx =>
        heq hπc (h' := MonoidHom.id _) (by rw [← MonoidHom.comp_assoc, hh, hk]) rfl hx
    exact ⟨MulEquiv.ofBijective k ⟨.of_comp (f := h) hhk.1, .of_comp (g := h) hkh.2⟩,
      (hπf k).2 hk⟩

end Surface.PuncturedExtension
