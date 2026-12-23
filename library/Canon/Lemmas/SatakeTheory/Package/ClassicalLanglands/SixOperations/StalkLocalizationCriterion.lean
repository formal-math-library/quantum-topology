import Mathlib.Algebra.EuclideanDomain.Defs
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Localization
import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Sections from stalkwise localisations

Let `W` be a module over the functions on an affine open `U` and `Λ` a linear map from `W` to the
sections of a sheaf of modules over `U` which at every point `x` of `U` induces the localisation of
`W` at the prime of `x`. Then `Λ` is bijective and the sheaf is localizing on `U`. For a sheaf of
`D_X`-modules this computes the sections on `U`, so a bound on the characteristic variety of `W`
gives holonomicity.

## Main results

* `AlgebraicGeometry.Scheme.Modules.bijective_of_stalk_localization`
* `AlgebraicGeometry.Scheme.Modules.isLocalizingOn_of_stalk_localization`
* `ClassicalLanglands.bijective_of_stalk_localization`
-/

universe u w

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace SatakePackage.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {F : X.Modules} {U : X.Opens} (hU : IsAffineOpen U)
  {W : Type w} [AddCommGroup W] [Module Γ(X, U) W] (Λ : W →ₗ[Γ(X, U)] Γ(F, U))
  (surj : ∀ (x : X) (hx : x ∈ U) (V : X.Opens) (hxV : x ∈ V) (hVU : V ≤ U) (t : Γ(F, V)),
    ∃ (w : W) (s : Γ(X, U)), x ∈ X.basicOpen s ∧ F.presheaf.germ U x hx (Λ w) =
      F.presheaf.germ V x hxV (X.presheaf.map (homOfLE hVU).op s • t))
  (inj : ∀ (x : X) (hx : x ∈ U) (w : W), F.presheaf.germ U x hx (Λ w) = 0 →
    ∃ s : Γ(X, U), x ∈ X.basicOpen s ∧ s • w = 0)

include hU inj in
/-- An element whose image vanishes on a basic open subset is killed by a power of the
function. -/
theorem exists_pow_smul_eq_zero_of_stalk_localization (g : Γ(X, U)) (w : W)
    (hw : F.res (X.basicOpen_le g) (Λ w) = 0) : ∃ n : ℕ, g ^ n • w = 0 := by
  have : g ∈ (Ideal.torsionOf Γ(X, U) W w).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro p ⟨hp, hprime⟩
    by_contra hg
    let q : Spec Γ(X, U) := ⟨p, hprime⟩
    have hx (s : Γ(X, U)) (hs : s ∉ p) : hU.fromSpec q ∈ X.basicOpen s := by
      have : q ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen s := by
        rw [hU.fromSpec_preimage_basicOpen]
        exact hs
      exact this
    have hmem (s : Γ(X, U)) (hs : hU.fromSpec q ∈ X.basicOpen s) : s ∉ p := by
      have h : q ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen s := hs
      rwa [hU.fromSpec_preimage_basicOpen] at h
    obtain ⟨s, hs, h0⟩ := inj _ (X.basicOpen_le g (hx g hg)) w (by
      rw [← F.presheaf.germ_res_apply (homOfLE (X.basicOpen_le g)) _ (hx g hg)]
      exact (congrArg _ hw).trans (map_zero _))
    exact hmem s hs (hp ((Ideal.mem_torsionOf_iff w s).2 h0))
  obtain ⟨n, hn⟩ := this
  exact ⟨n, (Ideal.mem_torsionOf_iff w _).1 hn⟩

include hU surj inj in
/-- A section on a basic open subset becomes, after multiplication by a power of the function, an
image. -/
theorem exists_res_eq_pow_smul_of_stalk_localization (f : Γ(X, U))
    (t : Γ(F, X.basicOpen f)) : ∃ (n : ℕ) (w : W), F.res (X.basicOpen_le f) (Λ w) =
      X.presheaf.map (homOfLE (X.basicOpen_le f)).op f ^ n • t := by
  classical
  have hle := X.basicOpen_le f
  -- around each point of `D(f)` a multiple of `t` is an image, on the open where the multiplier
  -- is invertible
  have loc : ∀ x : X.basicOpen f, ∃ (w : W) (s : Γ(X, U)) (h : X.basicOpen s ≤ X.basicOpen f),
      x.1 ∈ X.basicOpen s ∧ F.res (X.basicOpen_le s) (Λ w) =
        X.presheaf.map (homOfLE (X.basicOpen_le s)).op s • F.res h t := by
    rintro ⟨x, hx⟩
    obtain ⟨w, s, hs, hgerm⟩ := surj x (hle hx) _ hx hle t
    obtain ⟨V, hxV, iU, iD, he⟩ := F.presheaf.germ_eq x (hle hx) hx _ _ hgerm
    obtain ⟨g, hg, hxg⟩ := hU.exists_basicOpen_le (V := V ⊓ X.basicOpen f)
      ⟨x, hxV, hx⟩ (hle hx)
    have hD : X.basicOpen (g * s) ≤ X.basicOpen g := by
      rw [X.basicOpen_mul]; exact inf_le_left
    have hV : X.basicOpen (g * s) ≤ V := hD.trans (hg.trans inf_le_left)
    have hDf : X.basicOpen (g * s) ≤ X.basicOpen f := hD.trans (hg.trans inf_le_right)
    refine ⟨g • w, g * s, hDf, by rw [X.basicOpen_mul]; exact ⟨hxg, hs⟩, ?_⟩
    have he' : F.res iU.le (Λ w) = F.res iD.le (X.presheaf.map (homOfLE hle).op s • t) := he
    rw [_root_.map_smul, res_smul, ← res_res iU.le hV, he', res_smul, res_smul, res_res, map_mul,
      mul_smul]
    simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
  choose w s hsf hxs hw using loc
  -- finitely many of them generate an ideal containing a power of `f`
  have hf : f ∈ (Ideal.span (Set.range s)).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro p ⟨hp, hprime⟩
    by_contra hfp
    let q : Spec Γ(X, U) := ⟨p, hprime⟩
    have hqf : hU.fromSpec q ∈ X.basicOpen f := by
      have h : q ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen f := by
        rw [hU.fromSpec_preimage_basicOpen]
        exact hfp
      exact h
    have h : q ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen (s ⟨_, hqf⟩) := hxs ⟨_, hqf⟩
    rw [hU.fromSpec_preimage_basicOpen] at h
    exact h (hp (Ideal.subset_span ⟨_, rfl⟩))
  obtain ⟨n, hn⟩ := hf
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hn
  let S := c.support
  have key : ∀ i j, ∃ N : ℕ, (s i * s j) ^ N • (s j • w i - s i • w j) = 0 := fun i j => by
    refine exists_pow_smul_eq_zero_of_stalk_localization hU Λ inj _ _ ?_
    have hi : X.basicOpen (s i * s j) ≤ X.basicOpen (s i) := by
      rw [X.basicOpen_mul]; exact inf_le_left
    have hj : X.basicOpen (s i * s j) ≤ X.basicOpen (s j) := by
      rw [X.basicOpen_mul]; exact inf_le_right
    have h1 := congr(F.res hi $(hw i))
    have h2 := congr(F.res hj $(hw j))
    rw [res_res, res_smul, res_res] at h1 h2
    simp only [map_sub, _root_.map_smul, res] at h1 h2 ⊢
    rw [F.map_smul, F.map_smul]
    simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
      at h1 h2 ⊢
    rw [h1, h2, smul_comm, sub_self]
  choose N hN using key
  let M := (S ×ˢ S).sup fun p => N p.1 p.2
  let w' := fun i => s i ^ M • w i
  let s' := fun i => s i ^ (M + 1)
  have hcross : ∀ i ∈ S, ∀ j ∈ S, s' j • w' i = s' i • w' j := fun i hi j hj => by
    have hle' : N i j ≤ M :=
      Finset.le_sup (f := fun p => N p.1 p.2) (Finset.mem_product.2 ⟨hi, hj⟩ : (i, j) ∈ S ×ˢ S)
    have h : (s i * s j) ^ M • (s j • w i - s i • w j) = 0 := by
      rw [← Nat.sub_add_cancel hle', pow_add, mul_smul, hN, smul_zero]
    rw [smul_sub, sub_eq_zero] at h
    simp only [w', s', smul_smul] at h ⊢
    calc (s j ^ (M + 1) * s i ^ M) • w i = ((s i * s j) ^ M * s j) • w i := by
          congr 1; ring
      _ = ((s i * s j) ^ M * s i) • w j := h
      _ = (s i ^ (M + 1) * s j ^ M) • w j := by congr 1; ring
  -- `f ^ m` is a combination of the `s' i`
  obtain ⟨m, hm⟩ : f ∈ (Ideal.span (Set.range fun i : S => s' i)).radical := by
    have hle' : Ideal.span (Set.range fun i : S => s i) ≤
        (Ideal.span (Set.range fun i : S => s' i)).radical :=
      Ideal.span_le.2 (Set.range_subset_iff.2 fun i =>
        ⟨M + 1, Ideal.subset_span ⟨i, rfl⟩⟩)
    refine (Ideal.radical_mono hle').trans (Ideal.radical_idem _).le ⟨n, ?_⟩
    rw [← hc]
    exact Ideal.sum_mem _ fun i hi => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨i, hi⟩, rfl⟩)
  obtain ⟨a, ha⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hm
  refine ⟨m, ∑ i, a i • w' i, ?_⟩
  have hcov : X.basicOpen f ≤ ⨆ j : S, X.basicOpen (s j) := fun x hx => by
    by_contra hx'
    simp only [Opens.mem_iSup, not_exists] at hx'
    obtain ⟨q, rfl⟩ : x ∈ Set.range hU.fromSpec := hU.range_fromSpec.symm ▸ hle hx
    have hmem (r : Γ(X, U)) : hU.fromSpec q ∈ X.basicOpen r ↔ r ∉ q.asIdeal := by
      change q ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen r ↔ _
      rw [hU.fromSpec_preimage_basicOpen]
      rfl
    rw [hmem] at hx
    refine hx (q.2.mem_of_pow_mem m ?_)
    rw [← ha]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _
      (Ideal.pow_mem_of_mem _ (not_not.1 ((not_congr (hmem _)).1 (hx' i))) _ (by omega))
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨F.presheaf, F.isSheaf⟩ (fun j : S => X.basicOpen (s j))
    _ (fun j => homOfLE (hsf j)) hcov _ _ fun j => ?_
  change F.res (hsf j) (F.res hle _) = F.res (hsf j) _
  rw [res_res, res_smul]
  have hsj : IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le (s j))).op (s' j)) := by
    simp only [s', map_pow]
    exact (RingedSpace.isUnit_res_basicOpen X.toRingedSpace (s j)).pow _
  refine hsj.smul_left_cancel.1 ?_
  have hwj : s' j • (∑ i, a i • w' i) = f ^ m • w' j := by
    rw [← ha, Finset.smul_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [smul_comm, hcross i i.2 j j.2, mul_smul]
  rw [← res_smul, ← _root_.map_smul, hwj]
  simp only [w', s', _root_.map_smul, res_smul, map_pow]
  rw [hw]
  simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp, smul_smul]
  congr 1
  ring

include hU surj inj in
/-- A map to the sections on an affine open which localises on stalks is bijective. -/
theorem bijective_of_stalk_localization : Function.Bijective Λ := by
  have h1 : X.basicOpen (1 : Γ(X, U)) = U := X.basicOpen_of_isUnit isUnit_one
  refine ⟨(injective_iff_map_eq_zero _).2 fun w hw => ?_, fun t => ?_⟩
  · obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero_of_stalk_localization hU Λ inj 1 w
      ((congrArg _ hw).trans (map_zero _))
    simpa using hn
  · obtain ⟨n, w, hw⟩ := exists_res_eq_pow_smul_of_stalk_localization hU Λ surj inj 1
      (F.res (X.basicOpen_le _) t)
    refine ⟨w, res_injective_of_le (X.basicOpen_le _) h1.ge ?_⟩
    simpa using hw

include hU surj inj in
/-- A module with a map to its sections on an affine open which localises on stalks is localizing
there. -/
theorem isLocalizingOn_of_stalk_localization : F.IsLocalizingOn U where
  exists_lift f s :=
    have ⟨n, w, hw⟩ := exists_res_eq_pow_smul_of_stalk_localization hU Λ surj inj f s
    ⟨n, Λ w, hw⟩
  exists_torsion f t ht := by
    obtain ⟨w, rfl⟩ := (bijective_of_stalk_localization hU Λ surj inj).2 t
    obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero_of_stalk_localization hU Λ inj f w ht
    exact ⟨n, by rw [← _root_.map_smul, hn, map_zero]⟩

end SatakePackage.AlgebraicGeometry.Scheme.Modules
