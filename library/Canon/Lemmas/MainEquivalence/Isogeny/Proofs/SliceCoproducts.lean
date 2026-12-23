import Canon.Lemmas.MainEquivalence.Covectors.AffineDiagonal
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.SplitChart
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.SmoothCoproducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.PointEquivalences
import Canon.MainEquivalence.CentralCovering

/-!
# Coproducts with the translates of a point

Let `T` be a map of prestacks in groupoids with affine diagonals.  The points with a map from a
given point to their value have an affine diagonal, too.  If `T` is a central covering, the
translates of a point lift along square-zero thickenings there, so their coproducts are smooth over
all points.

## Main results

* `SatakeTheory.MainEquivalence.hasAffineDiagonal_sliceTotal`
* `SatakeTheory.MainEquivalence.IsCentralCovering.exists_smooth_coproduct`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack Opposite
open LanglandsSpectral (sliceTotal)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {W V : ClassicalPrestack k}
  {T : W.toBasedCategory ⥤ᵇ V.toBasedCategory}

section Slices

theorem exists_lift_iso_of_eq {q : W.obj ⥤ CommAlgCat.{u} k} (hq : q = W.p) (a : W.obj)
    {S : CommAlgCat.{u} k} (f : q.obj a ⟶ S) :
    ∃ (b : W.obj) (m : a ⟶ b) (e : S ≅ q.obj b), q.map m = f ≫ e.hom := by
  subst hq
  exact W.exists_lift_iso a f

theorem exists_factor_of_eq {q : W.obj ⥤ CommAlgCat.{u} k} (hq : q = W.p) {a b c : W.obj}
    (m : a ⟶ b) (n : a ⟶ c) (g : q.obj b ⟶ q.obj c) (h : q.map n = q.map m ≫ g) :
    ∃ χ : b ⟶ c, q.map χ = g ∧ m ≫ χ = n := by
  subst hq
  exact W.exists_factor m n g h

theorem hom_ext_of_factor_of_eq {q : W.obj ⥤ CommAlgCat.{u} k} (hq : q = W.p) {a b c : W.obj}
    (m : a ⟶ b) {χ χ' : b ⟶ c} (hp : q.map χ = q.map χ') (h : m ≫ χ = m ≫ χ') : χ = χ' := by
  subst hq
  exact W.hom_ext_of_factor m hp h

/-- **Slices of prestacks with affine diagonals have affine diagonals.** -/
theorem hasAffineDiagonal_sliceTotal (hW : W.HasAffineDiagonal) (hV : V.HasAffineDiagonal)
    (T : W.toBasedCategory ⥤ᵇ V.toBasedCategory) (d : V.obj) [Algebra.FiniteType k (V.p.obj d)] :
    (sliceTotal T d).HasAffineDiagonal := by
  rintro ⟨a, a'⟩ ⟨b, b'⟩
  change d ⟶ T.obj a at a'
  change d ⟶ T.obj b at b'
  obtain ⟨e, i, j, he, hef⟩ := hW a b
  obtain ⟨w, u, u', hu, -⟩ := hV d d
  obtain ⟨δ, ⟨hδ, hδ'⟩, -⟩ := hu (𝟙 d) (𝟙 d)
  obtain ⟨s, ⟨hs, hs'⟩, -⟩ := hu (a' ≫ T.map i) (b' ≫ T.map j)
  obtain ⟨C, p, q, hC, hCf⟩ := exists_pushout (V.p.map s) (V.p.map δ)
  obtain ⟨y, m, f, hm⟩ := exists_lift_iso_of_eq T.w e p
  obtain ⟨h, hh, hh'⟩ := V.exists_factor δ (s ≫ T.map m) (q ≫ f.hom) (by
    rw [V.p.map_comp, ← reassoc_of% hC.w]
    exact congrArg (V.p.map s ≫ ·) hm)
  have key : ∀ {z : W.obj} {z' : d ⟶ T.obj z} {r : e ⟶ z}, a' ≫ T.map (i ≫ r) = z' →
      b' ≫ T.map (j ≫ r) = z' → s ≫ T.map r = δ ≫ z' := fun {z z' r} h₁ h₂ => by
    refine (hu z' z').unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rw [reassoc_of% hs, ← T.map_comp, h₁]
    · rw [reassoc_of% hs', ← T.map_comp, h₂]
    · rw [reassoc_of% hδ]
    · rw [reassoc_of% hδ']
  have hi : a' ≫ T.map (i ≫ m) = h := by
    rw [T.map_comp, ← reassoc_of% hs, ← hh', reassoc_of% hδ]
  have hj : b' ≫ T.map (j ≫ m) = h := by
    rw [T.map_comp, ← reassoc_of% hs', ← hh', reassoc_of% hδ']
  refine ⟨⟨y, h⟩, ⟨i ≫ m, hi⟩, ⟨j ≫ m, hj⟩, fun {z} f₁ f₂ => ?_, fun ha hb => ?_⟩
  · obtain ⟨z, z'⟩ := z
    change d ⟶ T.obj z at z'
    obtain ⟨f₁, h₁⟩ := f₁
    obtain ⟨f₂, h₂⟩ := f₂
    change a' ≫ T.map f₁ = z' at h₁
    change b' ≫ T.map f₂ = z' at h₂
    obtain ⟨r, ⟨hr₁, hr₂⟩, hr⟩ := he f₁ f₂
    have hsr : s ≫ T.map r = δ ≫ z' := key (hr₁ ▸ h₁) (hr₂ ▸ h₂)
    have w : V.p.map s ≫ V.p.map (T.map r) = V.p.map δ ≫ V.p.map z' := by
      rw [← V.p.map_comp, ← V.p.map_comp, hsr]
    obtain ⟨t, ht, ht'⟩ := exists_factor_of_eq T.w m r (f.inv ≫ hC.desc _ _ w) (by
      refine Eq.trans ?_ (congrArg (· ≫ _) hm).symm
      rw [Category.assoc, f.hom_inv_id_assoc, hC.inl_desc]
      rfl)
    change V.p.map (T.map t) = _ at ht
    have htz : h ≫ T.map t = z' := by
      refine V.hom_ext_of_factor δ ?_ ?_
      · rw [V.p.map_comp, hh, ht, Category.assoc, f.hom_inv_id_assoc, hC.inr_desc]
      · rw [reassoc_of% hh', ← T.map_comp, ht', hsr]
    refine ⟨⟨t, htz⟩, ⟨Subtype.ext ?_, Subtype.ext ?_⟩, fun t' ⟨h₃, h₄⟩ => Subtype.ext ?_⟩
    · change (i ≫ m) ≫ t = f₁
      rw [Category.assoc, ht', hr₁]
    · change (j ≫ m) ≫ t = f₂
      rw [Category.assoc, ht', hr₂]
    · obtain ⟨t', hz⟩ := t'
      change h ≫ T.map t' = z' at hz
      have h₃' : (i ≫ m) ≫ t' = f₁ := congrArg Subtype.val h₃
      have h₄' : (j ≫ m) ≫ t' = f₂ := congrArg Subtype.val h₄
      have hm' : m ≫ t' = r := hr _ ⟨by rw [← h₃', Category.assoc], by rw [← h₄', Category.assoc]⟩
      refine hom_ext_of_factor_of_eq T.w m ?_ (hm'.trans ht'.symm)
      change V.p.map (T.map t') = V.p.map (T.map t)
      rw [ht, ← cancel_epi f.hom, f.hom_inv_id_assoc]
      refine hC.hom_ext ?_ ?_
      · rw [hC.inl_desc, ← hm', T.map_comp, V.p.map_comp]
        exact congrArg (· ≫ V.p.map (T.map t')) hm.symm
      · rw [hC.inr_desc, ← hz, V.p.map_comp, hh, Category.assoc]
  · have h₁ : Algebra.FiniteType k (V.p.obj (T.obj e)) := by
      have := hef ha hb
      rwa [← T.w] at this
    have := hCf h₁ inferInstance
    have h₂ : Algebra.FiniteType k (V.p.obj (T.obj y)) := .equiv this (CommAlgCat.algEquivOfIso f)
    change Algebra.FiniteType k (W.p.obj y)
    rwa [← T.w]

end Slices

variable {Γ : Type*} [Group Γ] {ρ : Γ →* W.baseCenter} {Ξ : Type*}
  {t : Ξ → W.toBasedCategory ⥤ᵇ W.toBasedCategory} {θ : ∀ ξ, T ⟶ (t ξ).comp T}

/-- The translates of a point lift along square-zero thickenings in its slice. -/
theorem IsCentralCovering.hasInfinitesimalLifting_translatedPoint (hT : IsCentralCovering ρ θ)
    (c : W.obj) (ξ : Ξ) :
    (sliceTotal T (T.obj c)).HasInfinitesimalLifting (translatedPoint θ c ξ) := by
  rintro ⟨z, z'⟩ ⟨z₀, z₀'⟩ ⟨p, hz⟩ hp hp₀ ⟨g₀, hg₀⟩
  let φ : T.obj c ⟶ T.obj ((t ξ).obj c) := (θ ξ).toNatTrans.app c
  have : IsIso φ := CoarseFunctor.isIso_transformation_app (θ ξ) c
  change T.obj c ⟶ T.obj z at z'
  change T.obj c ⟶ T.obj z₀ at z₀'
  change z' ≫ T.map p = z₀' at hz
  change φ ≫ T.map g₀ = z₀' at hg₀
  obtain ⟨g, hg, hg'⟩ := hT.exists_lift (a := (t ξ).obj c) p hp hp₀ g₀ (inv φ ≫ z') (by
    rw [Category.assoc, hz, IsIso.inv_comp_eq, hg₀])
  exact ⟨⟨g, (congrArg (φ ≫ ·) hg').trans (IsIso.hom_inv_id_assoc φ z')⟩, Subtype.ext hg⟩

/-- **Coproducts with the translates of a point are smooth** over the other point. -/
theorem IsCentralCovering.exists_smooth_coproduct (hT : IsCentralCovering ρ θ)
    (hW : W.HasAffineDiagonal) (hV : V.HasAffineDiagonal) {c : W.obj}
    [Algebra.FiniteType k (W.p.obj c)] (ξ : Ξ) (x : (sliceTotal T (T.obj c)).obj)
    [Algebra.FiniteType k ((sliceTotal T (T.obj c)).p.obj x)] :
    ∃ (y : (sliceTotal T (T.obj c)).obj) (m : x ⟶ y) (n : translatedPoint θ c ξ ⟶ y),
      ((sliceTotal T (T.obj c)).p.map m).hom.toRingHom.Smooth ∧
        ∀ {z : (sliceTotal T (T.obj c)).obj} (f : x ⟶ z) (g : translatedPoint θ c ξ ⟶ z),
          ∃! s : y ⟶ z, m ≫ s = f ∧ n ≫ s = g := by
  have hc : Algebra.FiniteType k (W.p.obj c) := inferInstance
  have : Algebra.FiniteType k (V.p.obj (T.obj c)) := by rwa [← T.w] at hc
  have ht : Algebra.FiniteType k (W.p.obj ((t ξ).obj c)) := by rwa [← (t ξ).w] at hc
  obtain ⟨y, m, n, h, hf⟩ :=
    hasAffineDiagonal_sliceTotal hW hV T (T.obj c) x (translatedPoint θ c ξ)
  have := hf inferInstance ht
  exact ⟨y, m, n, CoarseFunctor.smooth_of_coproduct
    (hT.hasInfinitesimalLifting_translatedPoint c ξ) h, h⟩

end SatakeTheory.MainEquivalence

end
