/-
An endomorphism of a based module that does not raise a degree of the basis, and its associated
graded map.
-/
import Canon.Lemmas.Homology.HomogeneousClasses

/-!
# Endomorphisms that do not raise a degree

Let the generators `G` of the free module `G → R` have integral degrees `k`, let `F p` consist of
what is supported in degree at most `p`, and let `d` map every `F p` into itself.

* `StandardForms.AnnularFiltration.mainPart`: the part of `d` that keeps the degree; it differs
  from `d` by a map of `F p` into `F (p - 1)`, is the only such map, and squares to zero if `d`
  does.
* `StandardForms.AnnularFiltration.gradedEquiv`: the module is the direct sum of the quotients
  `F m / F (m - 1)`, and `mainPart d` becomes the map that `d` induces on them.
-/

open Cancellation

namespace StandardForms.AnnularFiltration

universe u

variable {R : Type u} [CommRing R] {G : Type*} [Fintype G] {k : G → ℤ}
  {d : (G → R) →ₗ[R] (G → R)} {F : ℤ → Submodule R (G → R)}

/-- The sum of the parts of `d` between generators of one degree. -/
def mainPart (k : G → ℤ) (d : (G → R) →ₗ[R] (G → R)) : (G → R) →ₗ[R] (G → R) :=
  ∑ m ∈ Finset.univ.image k, restrictTo k m ∘ₗ d ∘ₗ restrictTo k m

/-- What is supported in a degree that no generator has is zero. -/
theorem eq_zero_of_supportedIn {f : G → R} {m : ℤ} (hf : SupportedIn k m f)
    (hm : m ∉ Finset.univ.image k) : f = 0 := by
  funext x
  by_contra hx
  exact hm (Finset.mem_image.2 ⟨x, Finset.mem_univ x, hf x hx⟩)

/-- On a vector of degree `m` the main part is the part of degree `m` of the image. -/
theorem mainPart_of_supportedIn {f : G → R} {m : ℤ} (hf : SupportedIn k m f) :
    mainPart k d f = restrictTo k m (d f) := by
  rw [mainPart, LinearMap.sum_apply, Finset.sum_eq_single m]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, restrictTo_of_supportedIn hf, if_pos rfl]
  · intro n _ hn
    rw [LinearMap.comp_apply, LinearMap.comp_apply, restrictTo_of_supportedIn hf, if_neg hn,
      map_zero, map_zero]
  · intro hm
    simp [eq_zero_of_supportedIn hf hm]

/-- The main part keeps the degree. -/
theorem mainPart_supportedIn {f : G → R} {m : ℤ} (hf : SupportedIn k m f) :
    SupportedIn k m (mainPart k d f) := by
  rw [mainPart_of_supportedIn hf]
  exact supportedIn_restrictTo k m _

/-- The main part commutes with the restrictions to the degrees. -/
theorem restrictTo_mainPart (m : ℤ) (f : G → R) :
    restrictTo k m (mainPart k d f) = mainPart k d (restrictTo k m f) :=
  restrictTo_comp_of_mapsTo (σ := id) Function.injective_id
    (fun _ _ h => mainPart_supportedIn h) m f

section Filtration

variable (hF : ∀ p f, f ∈ F p ↔ ∀ x, f x ≠ 0 → k x ≤ p)

include hF

omit [Fintype G] in
/-- A vector of degree `m` lies in `F m`. -/
theorem mem_of_supportedIn {f : G → R} {m : ℤ} (hf : SupportedIn k m f) : f ∈ F m :=
  (hF m f).2 fun x hx => (hf x hx).le

omit [Fintype G] in
/-- The part of degree `m` lies in `F m`. -/
theorem restrictTo_mem (m : ℤ) (f : G → R) : restrictTo k m f ∈ F m :=
  mem_of_supportedIn hF (supportedIn_restrictTo k m f)

omit [Fintype G] in
/-- A vector of degree `m` in `F (m - 1)` is zero. -/
theorem eq_zero_of_supportedIn_of_mem {f : G → R} {m : ℤ} (hf : SupportedIn k m f)
    (hm : f ∈ F (m - 1)) : f = 0 := by
  funext x
  by_contra hx
  have h1 := (hF _ f).1 hm x hx
  have h2 := hf x hx
  omega

omit [Fintype G] in
/-- What lies in `F (m - 1)` has no part of degree `m`. -/
theorem restrictTo_eq_zero_of_mem {f : G → R} {m : ℤ} (hm : f ∈ F (m - 1)) :
    restrictTo k m f = 0 := by
  funext x
  rw [restrictTo_apply]
  by_cases hx : k x = m
  · rw [if_pos hx]
    by_contra hne
    have := (hF _ f).1 hm x hne
    omega
  · rw [if_neg hx]
    rfl

omit [Fintype G] in
/-- A vector of `F m` differs from its part of degree `m` by a vector of `F (m - 1)`. -/
theorem sub_restrictTo_mem {f : G → R} {m : ℤ} (hm : f ∈ F m) :
    f - restrictTo k m f ∈ F (m - 1) := by
  refine (hF _ _).2 fun x hx => ?_
  rw [Pi.sub_apply, restrictTo_apply] at hx
  by_cases hxm : k x = m
  · rw [if_pos hxm, sub_self] at hx
    exact absurd rfl hx
  · rw [if_neg hxm, sub_zero] at hx
    have := (hF m f).1 hm x hx
    omega

variable (hd : ∀ p, ∀ f ∈ F p, d f ∈ F p)

include hd

/-- The main part differs from `d` by a map of `F p` into `F (p - 1)`. -/
theorem sub_mainPart_mem {p : ℤ} {f : G → R} (hf : f ∈ F p) :
    (d - mainPart k d) f ∈ F (p - 1) := by
  rw [← sum_restrictTo k f, map_sum]
  refine Submodule.sum_mem _ fun m _ => ?_
  have hsupp := supportedIn_restrictTo k m f
  by_cases h0 : restrictTo k m f = 0
  · rw [h0, map_zero]
    exact zero_mem _
  have hmp : m ≤ p := by
    by_contra hlt
    refine h0 (funext fun x => ?_)
    by_contra hx
    have hxm : k x = m := hsupp x hx
    rw [restrictTo_apply, if_pos hxm] at hx
    exact hlt (hxm ▸ (hF p f).1 hf x hx)
  have h := sub_restrictTo_mem hF (hd m _ (restrictTo_mem hF m f))
  rw [LinearMap.sub_apply, mainPart_of_supportedIn hsupp]
  exact (hF _ _).2 fun x hx => ((hF _ _).1 h x hx).trans (by omega)

/-- If `d` squares to zero, so does its main part. -/
theorem mainPart_comp_self (hdd : d ∘ₗ d = 0) : mainPart k d ∘ₗ mainPart k d = 0 := by
  refine LinearMap.ext fun f => ?_
  rw [LinearMap.zero_apply, ← sum_restrictTo k f, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  have hm := restrictTo_mem hF m f
  have hg := mainPart_supportedIn (d := d) (supportedIn_restrictTo k m f)
  refine eq_zero_of_supportedIn_of_mem hF (mainPart_supportedIn hg) ?_
  have hlow := hd _ _ (sub_mainPart_mem hF hd hm)
  have hlast := sub_mainPart_mem hF hd (mem_of_supportedIn hF hg)
  have hz : d (d (restrictTo k m f)) = 0 := LinearMap.congr_fun hdd _
  simp only [LinearMap.sub_apply, map_sub, hz, zero_sub] at hlow hlast
  have h := Submodule.neg_mem _ (Submodule.add_mem _ hlow hlast)
  simpa only [LinearMap.comp_apply, neg_add_rev, neg_sub, neg_neg, sub_add_cancel] using h

end Filtration

section Graded

variable (hF : ∀ p f, f ∈ F p ↔ ∀ x, f x ≠ 0 → k x ≤ p)

/-- The class in `F m / F (m - 1)` of the part of degree `m`. -/
def gradedClass (m : ℤ) : (G → R) →ₗ[R] ↥(F m) ⧸ (F (m - 1)).submoduleOf (F m) :=
  (Submodule.mkQ _) ∘ₗ LinearMap.codRestrict (F m) (restrictTo k m) (restrictTo_mem hF m)

/-- The part of degree `m` of a class in `F m / F (m - 1)`. -/
def gradedLift (m : ℤ) : (↥(F m) ⧸ (F (m - 1)).submoduleOf (F m)) →ₗ[R] (G → R) :=
  Submodule.liftQ _ (restrictTo k m ∘ₗ (F m).subtype) fun f hf =>
    restrictTo_eq_zero_of_mem hF (f := (f : G → R)) hf

omit [Fintype G] in
/-- Taking the part of degree `m` of a class and then its class gives the class back. -/
theorem gradedClass_gradedLift (m : ℤ) (q : ↥(F m) ⧸ (F (m - 1)).submoduleOf (F m)) :
    gradedClass hF m (gradedLift hF m q) = q := by
  induction q using Submodule.Quotient.induction_on with
  | _ f =>
    refine (Submodule.Quotient.eq _).2 ?_
    have h := Submodule.neg_mem _ (sub_restrictTo_mem hF f.2)
    show restrictTo k m (restrictTo k m (f : G → R)) - (f : G → R) ∈ F (m - 1)
    rw [restrictTo_of_supportedIn (supportedIn_restrictTo k m (f : G → R)), if_pos rfl]
    rwa [neg_sub] at h

/-- The sum of the classes of the parts of all degrees. -/
def gradedHom : (G → R) →ₗ[R] DirectSum ℤ fun m => ↥(F m) ⧸ (F (m - 1)).submoduleOf (F m) :=
  ∑ m ∈ Finset.univ.image k,
    DirectSum.lof R ℤ (fun m => ↥(F m) ⧸ (F (m - 1)).submoduleOf (F m)) m ∘ₗ gradedClass hF m

/-- The summand of degree `m` of the sum of the classes. -/
theorem component_gradedHom (f : G → R) (m : ℤ) :
    gradedHom hF f m = gradedClass hF m f := by
  rw [gradedHom, LinearMap.sum_apply, DFinsupp.finsetSum_apply, Finset.sum_eq_single m]
  · exact DirectSum.lof_apply R m _
  · intro n _ hn
    exact DirectSum.of_eq_of_ne n m _ hn.symm
  · intro hm
    have h0 : restrictTo k m f = 0 := eq_zero_of_supportedIn (supportedIn_restrictTo k m f) hm
    have hz : gradedClass hF m f = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (by
        show restrictTo k m f ∈ F (m - 1)
        rw [h0]
        exact zero_mem _)
    rw [LinearMap.comp_apply, hz, map_zero]
    rfl

/-- **The module is the direct sum of the successive quotients.** -/
def gradedEquiv :
    (G → R) ≃ₗ[R] DirectSum ℤ fun m => ↥(F m) ⧸ (F (m - 1)).submoduleOf (F m) :=
  LinearEquiv.ofLinearMap (gradedHom hF) (DirectSum.toModule R ℤ (G → R) (gradedLift hF))
    (by
      refine DirectSum.linearMap_ext R fun m => LinearMap.ext fun q => DFinsupp.ext fun n => ?_
      change gradedHom hF (DirectSum.toModule R ℤ (G → R) (gradedLift hF)
        (DirectSum.lof R ℤ (fun m => ↥(F m) ⧸ (F (m - 1)).submoduleOf (F m)) m q)) n =
          DirectSum.lof R ℤ (fun m => ↥(F m) ⧸ (F (m - 1)).submoduleOf (F m)) m q n
      rw [DirectSum.toModule_lof, component_gradedHom]
      rcases eq_or_ne n m with rfl | hn
      · rw [DirectSum.lof_apply, gradedClass_gradedLift]
      · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne m n _ hn]
        induction q using Submodule.Quotient.induction_on with
        | _ f =>
          refine (Submodule.Quotient.mk_eq_zero _).2 ?_
          show restrictTo k n (restrictTo k m (f : G → R)) ∈ F (n - 1)
          rw [restrictTo_of_supportedIn (supportedIn_restrictTo k m (f : G → R)), if_neg hn]
          exact zero_mem _)
    (by
      refine LinearMap.ext fun f => ?_
      simp only [gradedHom, LinearMap.comp_apply, LinearMap.sum_apply, map_sum,
        DirectSum.toModule_lof, LinearMap.id_coe, id_eq]
      refine (Finset.sum_congr rfl fun m _ => ?_).trans (sum_restrictTo k f)
      show restrictTo k m (restrictTo k m f) = _
      rw [restrictTo_of_supportedIn (supportedIn_restrictTo k m f), if_pos rfl])

/-- The summand of degree `m` of the image is the class of the part of degree `m`. -/
theorem gradedEquiv_apply (f : G → R) (m : ℤ) :
    gradedEquiv hF f m = Submodule.Quotient.mk ⟨restrictTo k m f, restrictTo_mem hF m f⟩ :=
  component_gradedHom hF f m

/-- A vector of degree `m` goes to its class in the summand of degree `m`. -/
theorem gradedEquiv_of_supportedIn {f : G → R} {m : ℤ} (hf : SupportedIn k m f) :
    gradedEquiv hF f = DirectSum.lof R ℤ (fun m => ↥(F m) ⧸ (F (m - 1)).submoduleOf (F m)) m
      (Submodule.Quotient.mk ⟨f, mem_of_supportedIn hF hf⟩) := by
  refine DFinsupp.ext fun n => ?_
  rw [gradedEquiv_apply]
  rcases eq_or_ne n m with rfl | hn
  · rw [DirectSum.lof_apply]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    show restrictTo k n f = f
    rw [restrictTo_of_supportedIn hf, if_pos rfl]
  · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne m n _ hn]
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    show restrictTo k n f ∈ F (n - 1)
    rw [restrictTo_of_supportedIn hf, if_neg hn]
    exact zero_mem _

/-- The map that `d` induces on `F m / F (m - 1)`. -/
def inducedMap (hd : ∀ p, ∀ f ∈ F p, d f ∈ F p) (m : ℤ) :
    (↥(F m) ⧸ (F (m - 1)).submoduleOf (F m)) →ₗ[R] ↥(F m) ⧸ (F (m - 1)).submoduleOf (F m) :=
  Submodule.mapQ _ _ (d.restrict (hd m)) fun f hf => hd (m - 1) f hf

/-- **The main part is the map that `d` induces on the successive quotients.** -/
theorem gradedEquiv_mainPart (hd : ∀ p, ∀ f ∈ F p, d f ∈ F p) (f : G → R) (m : ℤ) :
    gradedEquiv hF (mainPart k d f) m = inducedMap hd m (gradedEquiv hF f m) := by
  rw [gradedEquiv_apply, gradedEquiv_apply]
  refine (Submodule.Quotient.eq _).2 ?_
  show restrictTo k m (mainPart k d f) - d (restrictTo k m f) ∈ F (m - 1)
  have h := Submodule.neg_mem _ (sub_mainPart_mem hF hd (restrictTo_mem hF m f))
  rw [LinearMap.sub_apply, neg_sub] at h
  rwa [restrictTo_mainPart]

end Graded

end StandardForms.AnnularFiltration
