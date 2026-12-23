/-
Galois descent for the lift of a central homomorphism on a category of 1-morphisms.
-/
import Canon.HigherFusion.FusionTwo.DrinfeldCentre
import Canon.Lemmas.TopologicalTheories.Fusion.LiftHom.Averaging
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Galois descent on 1-morphisms

Let `U` be a central homomorphism into `2Vect_G^ω`.  On the 1-morphisms `b ⟶ b'` a Galois datum
attaches to each `f` an extension `W f` with a point `ρ : U (W f) ⟶ U f` whose conjugates come
from automorphisms `γ x` with fixed part `f`, such that every 2-morphism `U f ⟶ U f'` is the image
of a unique `f ⟶ W f'` followed by the point.  Then the lift to the centre is fully faithful, and
it is essentially surjective when the images dominate.

* `FarTopology.Fusion.GaloisDatum`: the datum.
* `FarTopology.Fusion.GaloisDatum.mem_essImage_of_retraction`: central retracts of extensions.
* `FarTopology.Fusion.GaloisDatum.isEquivalence_lift`: the lift is an equivalence.
-/

universe z w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.GradedTwoVect PointConjugation

variable {k : Type z} [Field k] {G : Type} [Group G] {ω : (Fin 4 → G) → kˣ}
  {hω : IsNormalizedCocycle ω} {Z : Type u} [Bicategory.{w, v} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  (K : CentralHomomorphism Br (GradedTwoVect.monoidal ω hω))

/-- A Galois datum of a central homomorphism on the 1-morphisms `b ⟶ b'`. -/
structure GaloisDatum (b b' : Z) where
  /-- The extension of a 1-morphism. -/
  W : (b ⟶ b') → (b ⟶ b')
  /-- The point of the image of the extension. -/
  ρ (f : b ⟶ b') : K.map (W f) ⟶ K.map f
  /-- The automorphisms of the extension. -/
  γ (x : G) (f : b ⟶ b') : W f ⟶ W f
  /-- The inclusion of a 1-morphism in its extension. -/
  ι (f : b ⟶ b') : f ⟶ W f
  /-- The inclusion followed by the point is the identity. -/
  ι_ρ (f : b ⟶ b') : K.map₂ (ι f) ≫ ρ f = 𝟙 _
  /-- The conjugates of the point. -/
  related_ρ (x : G) (f : b ⟶ b') :
    Related (K.cell (W f)) (K.cell f) (point x) (ρ f) (K.map₂ (γ x f) ≫ ρ f)
  /-- The points see all 2-morphisms, once each. -/
  bijective (f f' : b ⟶ b') : Function.Bijective fun φ : f ⟶ W f' => K.map₂ φ ≫ ρ f'
  /-- The inclusion is a monomorphism. -/
  mono_ι (f : b ⟶ b') : Mono (ι f)
  /-- What the automorphisms fix comes from the 1-morphism. -/
  fixed {f f' : b ⟶ b'} (φ : f ⟶ W f') (h : ∀ x, φ ≫ γ x f' = φ) :
    ∃ ψ : f ⟶ f', ψ ≫ ι f' = φ

variable {K} {b b' : Z}

/-- The conjugates of a point seen through a 2-morphism of `Z`. -/
theorem GaloisDatum.conj_map_comp_ρ (D : GaloisDatum K b b') (x : G) {f f' : b ⟶ b'}
    (φ : f ⟶ D.W f') :
    conj ((K.lift b b').obj f) ((K.lift b b').obj f') x (K.map₂ φ ≫ D.ρ f') =
      K.map₂ (φ ≫ D.γ x f') ≫ D.ρ f' := by
  refine unique (related_conj x _) ?_
  rw [K.map₂_comp, Category.assoc]
  exact (Related.of_compatible (K.cell_map₂ φ) _).comp (D.related_ρ x f')

/-- The lift is faithful. -/
theorem GaloisDatum.faithful_lift (D : GaloisDatum K b b') : (K.lift b b').Faithful where
  map_injective {f f' ψ ψ'} h := by
    have h' : K.map₂ ψ = K.map₂ ψ' := congrArg Subtype.val h
    have := D.mono_ι f'
    refine (cancel_mono (D.ι f')).1 ((D.bijective f f').1 ?_)
    simp only [PrelaxFunctor.map₂_comp, h']

/-- **The lift is full.** -/
theorem GaloisDatum.full_lift (D : GaloisDatum K b b') : (K.lift b b').Full where
  map_surjective {f f'} θ := by
    obtain ⟨φ, hφ⟩ := (D.bijective f f').2 θ.1
    change K.map₂ φ ≫ D.ρ f' = θ.1 at hφ
    have hfix : ∀ x, φ ≫ D.γ x f' = φ := fun x => by
      refine (D.bijective f f').1 ((D.conj_map_comp_ρ x φ).symm.trans ?_)
      exact ((congrArg (conj ((K.lift b b').obj f) ((K.lift b b').obj f') x) hφ).trans
        (cellCompatible_iff_conj.1 θ.2 x)).trans hφ.symm
    obtain ⟨ψ, rfl⟩ := D.fixed φ hfix
    refine ⟨ψ, Subtype.ext ?_⟩
    rw [K.map₂_comp, Category.assoc, D.ι_ρ, Category.comp_id] at hφ
    exact hφ

variable [Fintype G]

/-- A central 1-morphism with a central 2-morphism to an extension that has a retraction comes
from the source. -/
theorem GaloisDatum.mem_essImage_of_retraction [IsIdempotentComplete (b ⟶ b')]
    (D : GaloisDatum K b b') (hG : (Fintype.card G : k) ≠ 0)
    (t : TwoHalfBraiding.Hom (K.halfBraiding b) (K.halfBraiding b')) {f : b ⟶ b'}
    {i : t.hom ⟶ ((K.lift b b').obj (D.W f)).hom}
    (hi : CellCompatible t.cell ((K.lift b b').obj (D.W f)).cell i)
    {p : ((K.lift b b').obj (D.W f)).hom ⟶ t.hom} (hip : i ≫ p = 𝟙 _) :
    (K.lift b b').essImage t := by
  have := D.faithful_lift
  have := D.full_lift
  let W := (K.lift b b').obj (D.W f)
  obtain ⟨r, hr, hir⟩ := exists_retraction (F := t) (H := W) hG hi hip
  let ε : W ⟶ W := (⟨r, hr⟩ : W ⟶ t) ≫ (⟨i, hi⟩ : t ⟶ W)
  obtain ⟨φ, hφ⟩ := (K.lift b b').map_surjective ε
  have hidem : φ ≫ φ = φ := (K.lift b b').map_injective (by
    rw [Functor.map_comp, hφ]
    refine Subtype.ext ?_
    change (r ≫ i) ≫ r ≫ i = r ≫ i
    rw [Category.assoc, reassoc_of% hir])
  obtain ⟨m, j, q, hjq, hqj⟩ := IsIdempotentComplete.idempotents_split (D.W f) φ hidem
  refine ⟨m, ⟨?_⟩⟩
  refine { hom := (K.lift b b').map j ≫ (⟨r, hr⟩ : W ⟶ t)
           inv := (⟨i, hi⟩ : t ⟶ W) ≫ (K.lift b b').map q
           hom_inv_id := ?_, inv_hom_id := ?_ }
  · have : (⟨r, hr⟩ : W ⟶ t) ≫ (⟨i, hi⟩ : t ⟶ W) = (K.lift b b').map φ := hφ.symm
    simp only [Category.assoc]
    rw [reassoc_of% this, ← Functor.map_comp, ← Functor.map_comp, ← hqj, Category.assoc, hjq,
      Category.comp_id, hjq]
    exact (K.lift b b').map_id m
  · simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, hqj, hφ]
    refine Subtype.ext ?_
    change i ≫ (r ≫ i) ≫ r = 𝟙 t.hom
    rw [Category.assoc, hir, Category.comp_id, hir]

/-- **The lift is essentially surjective**: a dual point makes every central 1-morphism whose
underlying 1-morphism is a retract of an image a central retract of an extension. -/
theorem GaloisDatum.essSurj_lift [IsIdempotentComplete (b ⟶ b')] (D : GaloisDatum K b b')
    (hG : (Fintype.card G : k) ≠ 0)
    (s : ∀ f : b ⟶ b', K.map f ⟶ K.map (D.W f))
    (hs : ∀ (x : G) (f : b ⟶ b'),
      conj ((K.lift b b').obj f) ((K.lift b b').obj (D.W f)) x (s f) ≫ D.ρ f =
        if x = 1 then 𝟙 _ else 0)
    (hdom : ∀ t : K.obj b ⟶ K.obj b',
      ∃ (f : b ⟶ b') (e : t ⟶ K.map f) (p : K.map f ⟶ t), e ≫ p = 𝟙 t) :
    (K.lift b b').EssSurj where
  mem_essImage t := by
    obtain ⟨f, e, p, hep⟩ := hdom t.hom
    let F := (K.lift b b').obj f
    let W := (K.lift b b').obj (D.W f)
    have hiρ : (∑ x : G, conj t W x (e ≫ s f)) ≫ D.ρ f = e :=
      sum_conj_comp (F := t) (H := F) (K := W) e (s f) (D.ρ f) fun x => hs x f
    exact D.mem_essImage_of_retraction hG t
      (cellCompatible_sum_conj t W (e ≫ s f)) (p := D.ρ f ≫ p)
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) hiρ)).trans hep)

/-- **A dominant Galois datum makes the lift an equivalence.** -/
theorem GaloisDatum.isEquivalence_lift [IsIdempotentComplete (b ⟶ b')] (D : GaloisDatum K b b')
    (hG : (Fintype.card G : k) ≠ 0)
    (s : ∀ f : b ⟶ b', K.map f ⟶ K.map (D.W f))
    (hs : ∀ (x : G) (f : b ⟶ b'),
      conj ((K.lift b b').obj f) ((K.lift b b').obj (D.W f)) x (s f) ≫ D.ρ f =
        if x = 1 then 𝟙 _ else 0)
    (hdom : ∀ t : K.obj b ⟶ K.obj b',
      ∃ (f : b ⟶ b') (e : t ⟶ K.map f) (p : K.map f ⟶ t), e ≫ p = 𝟙 t) :
    (K.lift b b').IsEquivalence :=
  { faithful := D.faithful_lift
    full := D.full_lift
    essSurj := D.essSurj_lift hG s hs hdom }

end FarTopology.Fusion

end
