/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.CutParts
import Canon.Lemmas.SatakeTheory.LoopCoproduct.ClosedPart

/-!
# Restriction to a fibre, part by part

A smooth variety need not have one dimension, so its functions are a shift of the constant complex
only on the parts of one dimension. Restriction to a fibre is bijective on maps when it is on the
maps between the parts, and so it is for the complexes that are constant on the parts when it is for
the constant ones.

## Main results

* `SatakeTheory.LoopCoproduct.bijective_map_of_parts_left`,
  `SatakeTheory.LoopCoproduct.bijective_map_of_parts_right`
* `SatakeTheory.LoopCoproduct.bijective_star_map_of_parts`
-/

universe u v w t

open CategoryTheory Limits Pretriangulated AlgebraicGeometry TopologicalSpace
  ClassicalLanglands.ProperComparison LanglandsSatake

noncomputable section

namespace SatakeTheory.LoopCoproduct

/-- Bijectivity of a functor on the maps out of an object passes to its retracts. -/
theorem bijective_map_of_retract_left {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D)
    {A B R : C} (r : Retract R A) (h : Function.Bijective fun f : A ⟶ B => G.map f) :
    Function.Bijective fun f : R ⟶ B => G.map f :=
  (opEquiv _ _).bijective.comp ((bijective_map_of_retract G.op r.op
    ((opEquiv _ _).symm.bijective.comp (h.comp (opEquiv _ _).bijective))).comp
      (opEquiv (.op B) (.op R)).symm.bijective)

section Split

variable {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C] {ι : Type t} [Finite ι]
  {D : ι → Type*} [∀ i, Category* (D i)] [∀ i, Preadditive (D i)] {r : ∀ i, C ⥤ D i}
  {e : ∀ i, D i ⥤ C} (S : SplitFamily r e) {E : Type*} [Category* E] [Preadditive E] (F : C ⥤ E)
  [F.Additive] {M N : C}

include S

/-- A functor is bijective on the maps out of an object when it is on those out of its parts. -/
theorem bijective_map_of_parts_left
    (h : ∀ i, Function.Bijective fun f : (e i).obj ((r i).obj M) ⟶ N => F.map f) :
    Function.Bijective fun f : M ⟶ N => F.map f := by
  have he : (S.mapOutEquiv F M (F.obj N)) ∘ (fun f : M ⟶ N => F.map f) =
      (Pi.map fun i (f : (e i).obj ((r i).obj M) ⟶ N) => F.map f) ∘ S.mapOutEquiv (𝟭 C) M N := by
    funext f i
    exact (F.map_comp _ _).symm
  refine (Function.Bijective.of_comp_iff' (S.mapOutEquiv F M (F.obj N)).bijective _).1 ?_
  rw [he]
  exact (Function.Bijective.piMap h).comp (Equiv.bijective _)

/-- A functor is bijective on the maps to an object when it is on those to its parts. -/
theorem bijective_map_of_parts_right
    (h : ∀ i, Function.Bijective fun f : M ⟶ (e i).obj ((r i).obj N) => F.map f) :
    Function.Bijective fun f : M ⟶ N => F.map f := by
  have he : (S.mapInEquiv F (F.obj M) N) ∘ (fun f : M ⟶ N => F.map f) =
      (Pi.map fun i (f : M ⟶ (e i).obj ((r i).obj N)) => F.map f) ∘ S.mapInEquiv (𝟭 C) M N := by
    funext f i
    exact (F.map_comp _ _).symm
  refine (Function.Bijective.of_comp_iff' (S.mapInEquiv F (F.obj M) N).bijective _).1 ?_
  rw [he]
  exact (Function.Bijective.piMap h).comp (Equiv.bijective _)

end Split

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)]
  {O : Operations H} {F T : SmoothVariety k} {D : T.obj.left.Opens}

/-- The part off an open restricts to open subvarieties. -/
theorem IsClosedPart.pull {Y : SmoothVariety k} (j : Y ⟶ T) [IsOpenImmersion (toSchemeHom j)]
    {M K : H T} {t : M ⟶ K} (ht : IsClosedPart O D t) :
    IsClosedPart O (toSchemeHom j ⁻¹ᵁ D) ((O.pull j).map t) := by
  obtain ⟨e⟩ := O.nonempty_star_iso_pull j
  obtain ⟨h₀, h₁⟩ := (isClosedPart_iff_points O _).1
    (ht.star j (V := toSchemeHom j ⁻¹ᵁ D) fun _ => Iff.rfl)
  exact (isClosedPart_iff_points O _).2
    ⟨fun y hy => (h₀ y hy).of_iso ((O.star y).mapIso (e.symm.app K)), fun y hy =>
      (NatIso.isIso_map_iff (Functor.isoWhiskerRight e (O.star y)) t).1 (h₁ y hy)⟩

variable {ι : Type t} [Finite ι] [HasFiniteBiproducts (H T)] {V : ι → SmoothVariety k}
  (j : ∀ n, V n ⟶ T) [∀ n, IsOpenImmersion (toSchemeHom (j n))]
  (S : SplitFamily (fun n => O.pull (j n)) (fun n => O.push (j n)))

include S in
/-- **Restriction to a fibre for the complexes constant on the parts.** -/
theorem bijective_star_map_of_parts (i : F ⟶ T)
    (h : ∀ (B : H point) (K : H T) (t : (O.star (toPoint T)).obj B ⟶ K), IsClosedPart O D t →
      ∀ B' : H point, Function.Bijective fun f : (O.star (toPoint T)).obj B' ⟶ K =>
        (O.star i).map f)
    {M N K : H T}
    (hM : ∀ n, ∃ B : H point, Nonempty ((O.pull (j n)).obj M ≅
      (O.pull (j n)).obj ((O.star (toPoint T)).obj B)))
    (hN : ∀ n, ∃ B : H point, Nonempty ((O.pull (j n)).obj N ≅
      (O.pull (j n)).obj ((O.star (toPoint T)).obj B)))
    {t : N ⟶ K} (ht : IsClosedPart O D t) :
    Function.Bijective fun f : M ⟶ K => (O.star i).map f := by
  have hr : ∀ (n : ι) (A : H T),
      Nonempty (Retract ((O.push (j n)).obj ((O.pull (j n)).obj A)) A) := fun n A =>
    ⟨⟨S.partι A n, (S.adj n).unit.app A, S.partι_unit A n⟩⟩
  refine bijective_map_of_parts_left S (O.star i) fun n => ?_
  obtain ⟨B', ⟨a⟩⟩ := hM n
  refine bijective_map_of_retract_left (O.star i)
    ((Retract.ofIso ((O.push (j n)).mapIso a)).trans (hr n _).some) ?_
  refine bijective_map_of_parts_right S (O.star i) fun m => ?_
  obtain ⟨B, ⟨b⟩⟩ := hN m
  obtain ⟨K', t', ht'⟩ := exists_isClosedPart O D ((O.star (toPoint T)).obj B)
  obtain ⟨c, -⟩ := (ht.pull (j m)).exists_iso b (ht'.pull (j m))
  exact bijective_map_of_retract (O.star i)
    ((Retract.ofIso ((O.push (j m)).mapIso c)).trans (hr m _).some) (h B K' t' ht' B')

end SatakeTheory.LoopCoproduct

end
