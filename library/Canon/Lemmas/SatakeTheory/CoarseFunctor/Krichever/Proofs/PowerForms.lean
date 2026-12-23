import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ExteriorImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.FormValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.MovedProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.OperatorPowers

/-!
# Products of exterior powers

The tensor product of the exterior powers of two objects, pulled back to one space, is the exterior
product of the tensor products of their pullbacks.  Products of vectors at a point correspond to
each other.

## Main result

* `SatakeTheory.CoarseFunctor.exists_exteriorPower_tensor_iso`: products of exterior powers.
-/

universe v₁ v₂ u₁ u₂

noncomputable section

namespace SatakeTheory.CoarseFunctor

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒜 : 𝒮 → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] (F : TensorPullback 𝒜)

section

variable {I J : Type*} {T A Z Q B : 𝒮} {V : I → 𝒮} {a : T ⟶ A} {o : T ⟶ Z} {q : ∀ i, Z ⟶ V i}
  {g : A ⟶ B} {t : ∀ i, V i ⟶ B} (hg : ∀ i, a ≫ g = (o ≫ q i) ≫ t i) (O : 𝒜 B) (e : I → J)
  (l : List I) {m : J → (Q ⟶ B)} {r : Z ⟶ Q} (hr : ∀ i, r ≫ m (e i) = q i ≫ t i) {oQ : A ⟶ Q}
  (hoQ : ∀ j, oQ ≫ m j = g) (hQ : a ≫ oQ = o ≫ r)

include hr in
/-- A pulled back exterior power is an exterior product, with its vectors. -/
private theorem exists_map_exteriorPower_iso :
    ∃ Θ : (F.map r).obj (exteriorPower F m O (l.map e)) ≅
        (exteriorProduct (fun i => F.map (q i)) l).obj (fun i => (F.map (t i)).obj O),
      ∀ v : J → (𝟙_ _ ⟶ (F.map g).obj O),
        moveVector F hQ rfl (exteriorPowerVector F hoQ v) ≫ (F.map o).map Θ.hom =
          exteriorVector (F.map o) (fun i => moveVector F (hg i) rfl (v (e i)) ≫
            (F.comp rfl).inv.app ((F.map (t i)).obj O)) l := by
  obtain ⟨θ₁, h₁⟩ := exists_exteriorProduct_map_iso (F := fun j => F.map (m j))
    (F.map r ⋙ F.map o) (fun _ => O) e l
  obtain ⟨θ₂, h₂⟩ := exists_exteriorProduct_comp_iso (F := fun i => F.map (m (e i))) (F.map r)
    (F.map o) (fun _ => O) l
  obtain ⟨θ₃, h₃⟩ := exists_exteriorProduct_iso (F := fun i => F.map (m (e i)) ⋙ F.map r)
    (K := fun i => F.map (q i)) (A := fun _ => O) (B := fun i => (F.map (t i)).obj O) (F.map o)
      (fun i => (F.comp (hr i)).app O ≪≫ ((F.comp rfl).app O).symm) l
  refine ⟨(F.map r).mapIso θ₁ ≪≫ θ₂ ≪≫ θ₃, fun v => ?_⟩
  have i₁ : NatTrans.IsMonoidal (F.comp (rfl : o ≫ r = _)).inv := inferInstance
  have h₄ : moveVector F hQ rfl (exteriorPowerVector F hoQ v) =
      exteriorVector (F.map r ⋙ F.map o)
        (fun j => moveVector F hQ rfl (v j ≫ (F.comp (hoQ j)).inv.app O)) (l.map e) := by
    simp only [moveVector_eq_mapVector]
    exact (congrArg (fun x => (x ≫ _) ≫ _) (map_exteriorVector (F.map oQ) (F.map a) _ _)).trans
      ((congrArg (· ≫ _) (exteriorVector_app (F.comp hQ).hom _ _)).trans
        (exteriorVector_app (F.comp rfl).inv _ _))
  have h₅ (i : I) : moveVector F hQ rfl (v (e i) ≫ (F.comp (hoQ (e i))).inv.app O) ≫
      (F.map o).map ((F.comp (hr i)).hom.app O ≫ (F.comp rfl).inv.app O) =
        moveVector F (hg i) rfl (v (e i)) ≫ (F.comp rfl).inv.app ((F.map (t i)).obj O) := by
    have h₆ : o ≫ q i ≫ t i = (o ≫ q i) ≫ t i := (Category.assoc _ _ _).symm
    rw [moveVector_comp F (h := hg i) (h' := h₆) (hoQ (e i)) (hr i) hQ rfl,
      moveVector_comp_inv F rfl rfl h₆, Category.assoc, ← Functor.map_comp,
      Iso.inv_hom_id_app_assoc]
  rw [h₄]
  refine Eq.trans ?_ ((h₃ _).trans (congrArg (exteriorVector (F.map o) · l) (funext h₅)))
  rw [← h₂, ← h₁ fun j => moveVector F hQ rfl (v j ≫ (F.comp (hoQ j)).inv.app O)]
  simp

end

variable {I J : Type*} {T A Z Q D B X : 𝒮} {V : I → 𝒮} {a : T ⟶ A} {o : T ⟶ Z} {q : ∀ i, Z ⟶ V i}
  {g : A ⟶ B} {t : ∀ i, V i ⟶ B} {z : A ⟶ X} {s : ∀ i, V i ⟶ X}
  (hg : ∀ i, a ≫ g = (o ≫ q i) ≫ t i) (hz : ∀ i, a ≫ z = (o ≫ q i) ≫ s i) (O : 𝒜 B) (P : 𝒜 X)
  (e : I → J) (l : List I) {m : J → (Q ⟶ B)} {r : Z ⟶ Q} (hr : ∀ i, r ≫ m (e i) = q i ≫ t i)
  {oQ : A ⟶ Q} (hoQ : ∀ j, oQ ≫ m j = g) (hQ : a ≫ oQ = o ≫ r) {τ : I → (D ⟶ X)} {d : Z ⟶ D}
  (hd : ∀ i, d ≫ τ i = q i ≫ s i) {oD : A ⟶ D} (hoD : ∀ i, oD ≫ τ i = z) (hD : a ≫ oD = o ≫ d)

include hr hd in
/-- **Products of exterior powers** are exterior products of tensor products, with their vectors. -/
theorem exists_exteriorPower_tensor_iso :
    ∃ Θ : (F.map r).obj (exteriorPower F m O (l.map e)) ⊗ (F.map d).obj (exteriorPower F τ P l) ≅
        (exteriorProduct (fun i => F.map (q i)) l).obj
          (fun i => (F.map (t i)).obj O ⊗ (F.map (s i)).obj P),
      ∀ (v : J → (𝟙_ _ ⟶ (F.map g).obj O)) (c : I → (𝟙_ _ ⟶ (F.map z).obj P)),
        vectorMul (F.map o) (moveVector F hQ rfl (exteriorPowerVector F hoQ v))
            (moveVector F hD rfl (exteriorPowerVector F hoD c)) ≫ (F.map o).map Θ.hom =
          exteriorVector (F.map o) (fun i => formVector F (hg i) (hz i) (v (e i)) (c i)) l := by
  obtain ⟨θ₁, h₁⟩ := exists_map_exteriorPower_iso F hg O e l hr hoQ hQ
  have h := exists_map_exteriorPower_iso F hz P id l hd hoD hD
  rw [List.map_id] at h
  obtain ⟨θ₂, h₂⟩ := h
  obtain ⟨θ₃, h₃⟩ := exists_exteriorProduct_tensor_iso (F := fun i => F.map (q i))
    (F' := fun i => F.map (q i)) (K := fun i => F.map (q i)) (F.map o)
      (fun i => μIso (F.map (q i)) ((F.map (t i)).obj O) ((F.map (s i)).obj P)) l
  refine ⟨(θ₁ ⊗ᵢ θ₂) ≪≫ θ₃, fun v c => ?_⟩
  have h₄ (i : I) : NatTrans.IsMonoidal (F.comp (rfl : o ≫ q i = _)).inv := inferInstance
  rw [Iso.trans_hom, Functor.map_comp, ← Category.assoc]
  refine (congrArg (· ≫ _) (vectorMul_map _ _ _ _)).trans ?_
  rw [h₁, h₂, h₃]
  refine congrArg (exteriorVector (F.map o) · l) (funext fun i => ?_)
  rw [formVector, vectorMul_app]
  simp [vectorMul]

end SatakeTheory.CoarseFunctor

end
