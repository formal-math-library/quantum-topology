import Canon.Lemmas.LanglandsTheory.Kashiwara.Equations
import Canon.Lemmas.MainEquivalence.MovingDivisors.AffineFamilies
import Canon.Lemmas.SatakeTheory.Existence.Values.CoveredLocus

/-!
# Closed subfamilies of families of affine spaces

A surjective map between polynomial algebras over `S` gives a map of families of affine spaces over
the affine scheme of `S`, onto the closed part where its kernel vanishes.

## Main results

* `SatakeTheory.MainEquivalence.exists_subfamily`: the map.
* `SatakeTheory.MainEquivalence.coversLocus_subfamily`: the part.
-/

noncomputable section

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.ClassicalPrestack
open BunUnipotent (IsFreeExtension)
open LanglandsTheory.Kashiwara (CutOut)
open SatakeTheory (CoversLocus)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {S B C : CommAlgCat.{u} k} {f : S ⟶ B} {n : ℕ} {x : Fin n → B}
  {θ : (affineTower (affineBase S) n).toBasedCategory ⥤ᵇ (affineBase B).toBasedCategory}
  (hf : ∀ a, f ≫ fromBase θ a = fromBase (affineTowerProj (affineBase S) n) a)
  (hθ : ∀ a t, (fromBase θ a).hom (x t) = affineTowerCoord (affineBase S) n a t)

include hf hθ

/-- Maps of points of a family of affine spaces are maps under its algebra. -/
theorem exists_hom_of_fromBase {a b : (affineTower (affineBase S) n).obj}
    {φ : (affineTower (affineBase S) n).p.obj a ⟶ (affineTower (affineBase S) n).p.obj b}
    (h : fromBase θ a ≫ φ = fromBase θ b) :
    ∃ m : a ⟶ b, (affineTower (affineBase S) n).p.map m = φ := by
  obtain ⟨g, hg⟩ := exists_hom_affineBase (affineTowerProj (affineBase S) n) (φ := φ) (by
    rw [← hf, ← hf, Category.assoc, h])
  obtain ⟨m, -, hm⟩ := exists_affineTower_hom φ g hg fun t => by
    rw [← hθ, ← hθ, ← h]
    rfl
  exact ⟨m, hm⟩

/-- Points of a family of affine spaces are points of its algebra. -/
theorem exists_point_of_map (hx : IsFreeExtension f x) {R : CommAlgCat.{u} k} (h : B ⟶ R) :
    ∃ (a : (affineTower (affineBase S) n).obj)
      (e : (affineTower (affineBase S) n).p.obj a = R), fromBase θ a ≫ eqToHom e = h := by
  obtain ⟨q, hq⟩ := exists_fromBase_eq (X := affineBase R)
    (fun a => (f ≫ h) ≫ fromBase (BasedFunctor.id _) a) fun m =>
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (fromBase_comp_map (BasedFunctor.id _) m))
  obtain ⟨a, e, h₁, h₂⟩ := exists_affineTower_of_fromBase q (basePoint R) fun t => h.hom (x t)
  refine ⟨a, e, (hx R (f ≫ h) fun t => h.hom (x t)).unique ⟨?_, fun t => ?_⟩ ⟨rfl, fun _ => rfl⟩⟩
  · rw [← Category.assoc, hf]
    exact h₁.trans ((hq _).trans (Category.comp_id _))
  · exact (congrArg (eqToHom e).hom (hθ a t)).trans (h₂ t)

variable {r : ℕ} {g : S ⟶ C} {y : Fin r → C}
  {η : (affineTower (affineBase S) r).toBasedCategory ⥤ᵇ (affineBase C).toBasedCategory}
  (hg : ∀ a, g ≫ fromBase η a = fromBase (affineTowerProj (affineBase S) r) a)
  (hη : ∀ a t, (fromBase η a).hom (y t) = affineTowerCoord (affineBase S) r a t)
  {τ : B ⟶ C} (hfg : f ≫ τ = g)

include hg hfg in
/-- A map of algebras gives a map of families. -/
theorem exists_subfamily (hx : IsFreeExtension f x) :
    ∃ i : (affineTower (affineBase S) r).toBasedCategory ⥤ᵇ
        (affineTower (affineBase S) n).toBasedCategory,
      i.comp (affineTowerProj (affineBase S) n) = affineTowerProj (affineBase S) r ∧
        ∀ a, fromBase (i.comp θ) a = τ ≫ fromBase η a := by
  obtain ⟨i, hi, hc⟩ := exists_affineTower_lift (affineTowerProj (affineBase S) r)
    fun t : Fin n => ⟨fun a => (τ ≫ fromBase η a).hom (x t), fun {a b} m =>
      congrArg (fun φ : C ⟶ _ => (τ ≫ φ).hom (x t)) (fromBase_comp_map η m)⟩
  refine ⟨i, hi, fun a => (hx _ _ fun t => (τ ≫ fromBase η a).hom (x t)).unique
    ⟨?_, fun t => ?_⟩ ⟨rfl, fun _ => rfl⟩⟩
  · rw [fromBase_comp i θ, ← Category.assoc, hf, ← fromBase_comp i, hi, ← hg, ← hfg,
      Category.assoc]
  · rw [fromBase_comp i θ]
    exact (congrArg (eqToHom (i.w_obj a)).hom (hθ (i.obj a) t)).trans (hc a t)

variable {i : (affineTower (affineBase S) r).toBasedCategory ⥤ᵇ
    (affineTower (affineBase S) n).toBasedCategory}
  (hi : ∀ a, fromBase (i.comp θ) a = τ ≫ fromBase η a) (hτ : Function.Surjective τ.hom)

include hg hη hi hτ

omit hf hθ in
/-- It is bijective on maps if the map of algebras is surjective. -/
theorem bijective_subfamily_map (a b : (affineTower (affineBase S) r).obj) :
    Function.Bijective (i.map : (a ⟶ b) → _) := by
  have : (i.toFunctor ⋙ (affineTower (affineBase S) n).p).Faithful := i.w ▸ inferInstance
  have := Functor.Faithful.of_comp i.toFunctor (affineTower (affineBase S) n).p
  refine ⟨i.toFunctor.map_injective, fun m => ?_⟩
  obtain ⟨m', hm'⟩ := exists_hom_of_fromBase hg hη (a := a) (b := b)
    (φ := eqToHom (i.w_obj a).symm ≫ (affineTower (affineBase S) n).p.map m ≫ eqToHom (i.w_obj b))
    (by
      have h := fromBase_comp_hom i θ m
      rw [hi, hi, Category.assoc] at h
      exact CommAlgCat.hom_ext (AlgHom.ext fun c => by
        obtain ⟨d, rfl⟩ := hτ c
        exact congrArg (fun f => f.hom d) h))
  refine ⟨m', (affineTower (affineBase S) n).p.map_injective ?_⟩
  have h₄ := Functor.congr_hom i.w m'
  rw [Functor.comp_map] at h₄
  rw [h₄, hm']
  simp

/-- It covers the part where the kernel vanishes. -/
theorem coversLocus_subfamily (hy : IsFreeExtension g y) : CoversLocus i
    {a | ∀ b : B, τ.hom b = 0 → (fromBase θ a).hom b = 0} := by
  refine ⟨fun e _ b hb => ?_, fun w hw _ p => ?_⟩
  · have h := (fromBase_comp i θ e).symm.trans (hi e)
    have h' : fromBase θ (i.obj e) = τ ≫ fromBase η e ≫ eqToHom (i.w_obj e).symm := by
      rw [← Category.assoc, ← h]
      simp
    rw [h']
    exact (congrArg (fromBase η e ≫ eqToHom (i.w_obj e).symm).hom hb).trans (map_zero _)
  · obtain ⟨h₀, hh₀⟩ : ∃ h₀ : C ⟶ (affineTower (affineBase S) n).p.obj w,
        τ ≫ h₀ = fromBase θ w := by
      let l := Ideal.Quotient.liftₐ (RingHom.ker τ.hom) (fromBase θ w).hom fun b hb => hw b hb
      let q := Ideal.quotientKerAlgEquivOfSurjective hτ
      exact ⟨CommAlgCat.ofHom (l.comp q.symm.toAlgHom), CommAlgCat.hom_ext (AlgHom.ext fun b =>
        congrArg l (q.symm_apply_apply (Ideal.Quotient.mk _ b)))⟩
    obtain ⟨e, he, h₁⟩ := exists_point_of_map hg hη hy h₀
    let φ : (affineTower (affineBase S) n).p.obj w ⟶
        (affineTower (affineBase S) n).p.obj (i.obj e) :=
      eqToHom (he.symm.trans (i.w_obj e).symm)
    obtain ⟨m, hm⟩ := exists_hom_of_fromBase hf hθ (a := w) (b := i.obj e) (φ := φ) (by
      have h := (fromBase_comp i θ e).symm.trans (hi e)
      rw [← hh₀, ← h₁]
      have h' : fromBase θ (i.obj e) = (τ ≫ fromBase η e) ≫ eqToHom (i.w_obj e).symm := by
        rw [← h]
        simp
      rw [h']
      simp [φ])
    have hφ : Function.Bijective φ.hom := ConcreteCategory.bijective_of_isIso φ
    exact ⟨e, m, hm ▸ .of_bijective hφ, hm ▸ (PrimeSpectrum.comapEquiv
      (RingEquiv.ofBijective φ.hom.toRingHom hφ)).symm.surjective p⟩

omit hg hη hi hτ hf hθ in
/-- This part is cut out. -/
theorem cutOut_subfamily [IsNoetherianRing B] : CutOut (affineTower (affineBase S) n)
    {a | ∀ b : B, τ.hom b = 0 → (fromBase θ a).hom b = 0}
    {a | (RingHom.ker τ.hom).map (fromBase θ a).hom = ⊤} := by
  classical
  obtain ⟨G, hG⟩ := (isNoetherianRing_iff_ideal_fg B).1 inferInstance (RingHom.ker τ.hom)
  refine fun a _ => ⟨G.image (fromBase θ a).hom, fun b φ _ => ?_⟩
  have e (c : B) : ((affineTower (affineBase S) n).p.map φ).hom ((fromBase θ a).hom c) =
      (fromBase θ b).hom c := congrArg (fun f => f.hom c) (fromBase_comp_map θ φ)
  have h : (fun c => ((affineTower (affineBase S) n).p.map φ).hom ((fromBase θ a).hom c)) =
      (fromBase θ b).hom := funext e
  refine ⟨?_, ?_⟩
  · simp only [Finset.forall_mem_image, e]
    refine ⟨fun hb g hg => hb g (RingHom.mem_ker.1 (hG ▸ Ideal.subset_span hg)), fun hb c hc => ?_⟩
    exact RingHom.mem_ker.1 ((hG ▸ Ideal.span_le.2 fun g hg => RingHom.mem_ker.2 (hb hg) :
      RingHom.ker τ.hom ≤ RingHom.ker (fromBase θ b).hom) hc)
  · rw [← hG, Finset.coe_image, Set.image_image, h]
    exact iff_of_eq (congrArg (· = ⊤) (Ideal.map_span _ _))

end SatakeTheory.MainEquivalence

end
