/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FoundationalLemmas.FixedPoints.LevelBijective
import Canon.Lemmas.FoundationalLemmas.OmegaReplacement.Suspension
import Canon.Lemmas.FoundationalLemmas.OmegaReplacement.WeakEquivalence
import Canon.Lemmas.FurtherNotions.FunctionSpectrum
import Canon.Models.FurtherNotions.MapsFromRetract

/-!
# Spectra of maps from a compact space

For a compact Euclidean neighbourhood retract `K`, the spectrum `X^K` of maps from `K` to a spectrum
`X` depends on `X` only up to weak equivalence.

## Main results

* `FurtherNotions.weakEquivalences_functionMap_toReplacement`: for a compact space `K` the replacement
  `X → LX` induces a weak equivalence `X^K → (LX)^K`.
* `FurtherNotions.weakEquivalences_functionMap`: a weak equivalence `X → Y` induces a weak equivalence
  `X^K → Y^K` for every compact Euclidean neighbourhood retract `K`.
-/

open CategoryTheory Topology FoundationalLemmas.OmegaReplacement
open scoped unitInterval

noncomputable section

universe u

namespace FurtherNotions

variable {X : SequentialSpectrum.{u}} {K : Type u} [TopologicalSpace K] [CompactSpace K]
  [T2Space K]

omit [CompactSpace K] [T2Space K] in
/-- A cube of maps of height `0` comes from the spectrum. -/
theorem exists_mapLoop_of_height_zero [LocallyCompactSpace K] {k m : ℕ}
    (γ : GenLoop (Fin m) ((functionSpectrum (replacementObj X) K).space k)
      ((functionSpectrum (replacementObj X) K).base k))
    (h : ∀ (y : Fin m → I) (w : K),
      (show Telescope X k from (show C(K, Telescope X k) from γ y) w).height = 0) :
    ∃ δ : GenLoop (Fin m) ((functionSpectrum X K).space k) ((functionSpectrum X K).base k),
      (functionMap (toReplacement X) K).mapLoop k δ = γ := by
  let g : C((Fin m → I) × K, Telescope X k) := ContinuousMap.uncurry γ.1
  have hg : ∀ y, (g y).height < ((0 : ℕ) : ℝ) + 1 := fun y => by
    rw [show (g y).height = 0 from h y.1 y.2]; norm_num
  let d : C((Fin m → I) × K, X.space k) :=
    ⟨fun y => (g y).pt 0 (hg y), Telescope.continuous_pt_comp g.continuous 0 hg⟩
  refine ⟨⟨d.curry, fun y hy => ContinuousMap.ext fun w => ?_⟩,
    GenLoop.ext _ _ fun y => ContinuousMap.ext fun w => Telescope.unit_pt_zero (g (y, w)) (h y w)⟩
  exact Telescope.pt_congr (p := g (y, w)) (q := Telescope.base X k)
    (congrArg (fun f : C(K, Telescope X k) => f w) (γ.2 y hy)) 0 (hg (y, w))

variable (X K) in
/-- The height of a point of the spectrum of maps from `K` to the replacement. -/
abbrev heightAt {k : ℕ} (g : (functionSpectrum (replacementObj X) K).space k) (w : K) : ℝ :=
  (show Telescope X k from (show C(K, Telescope X k) from g) w).height

omit [CompactSpace K] [T2Space K] in
/-- The class of a cube of maps of height at most `M` is in the image of `π_* X^K`. -/
theorem exists_homotopyGroupMap_eq [LocallyCompactSpace K] (n : ℤ) (M : ℕ) :
    ∀ (j : ℕ) (γ : GenLoop (Fin (n.toNat + 2 + j))
        ((functionSpectrum (replacementObj X) K).space ((-n).toNat + 2 + j))
        ((functionSpectrum (replacementObj X) K).base ((-n).toNat + 2 + j))),
      (∀ y w, heightAt X K (γ y) w ≤ M) →
        ∃ z, (functionMap (toReplacement X) K).homotopyGroupMap n z =
          (functionSpectrum (replacementObj X) K).homotopyGroupOf n j (Quotient.mk' γ) := by
  induction M with
  | zero =>
    intro j γ h
    obtain ⟨δ, rfl⟩ := exists_mapLoop_of_height_zero γ fun y w =>
      le_antisymm (by simpa using h y w) (Telescope.height_nonneg _)
    exact ⟨(functionSpectrum X K).homotopyGroupOf n j (Quotient.mk' δ),
      SequentialSpectrum.Hom.homotopyGroupMap_of _ _ _ _⟩
  | succ M ih =>
    intro j γ h
    obtain ⟨z, hz⟩ := ih (j + 1) ((functionSpectrum (replacementObj X) K).suspendLoop _ _ γ)
      fun y w => height_step_le (y 0) (h _ w)
    exact ⟨z, hz.trans (SequentialSpectrum.homotopyGroupOf_suspension n j (Quotient.mk' γ))⟩

omit [CompactSpace K] [T2Space K] in
/-- A cube of maps to the spectrum that becomes null by a deformation of height at most `M` has
trivial class. -/
theorem homotopyGroupOf_eq_one_of_deformation (n : ℤ) (M : ℕ) :
    ∀ (j : ℕ) (δ : GenLoop (Fin (n.toNat + 2 + j))
        ((functionSpectrum X K).space ((-n).toNat + 2 + j))
        ((functionSpectrum X K).base ((-n).toNat + 2 + j)))
      (G : C((I × (Fin (n.toNat + 2 + j) → I)) × K, Telescope X ((-n).toNat + 2 + j))),
      (∀ y w, G ((0, y), w) = Telescope.unit X _ ((show C(K, X.space _) from δ y) w)) →
      (∀ y w, G ((1, y), w) = Telescope.base X _) →
      (∀ t, ∀ y ∈ Cube.boundary _, ∀ w, G ((t, y), w) = Telescope.base X _) →
      (∀ q, (G q).height ≤ M) →
        (functionSpectrum X K).homotopyGroupOf n j (Quotient.mk' δ) = 1 := by
  induction M with
  | zero =>
    intro j δ G h0 h1 hb hM
    refine (congrArg ((functionSpectrum X K).homotopyGroupOf n j) ?_).trans (map_one _)
    have hz : ∀ q, (G q).height < ((0 : ℕ) : ℝ) + 1 := fun q => by
      have := hM q
      push_cast at this ⊢
      linarith
    let d : C((I × (Fin (n.toNat + 2 + j) → I)) × K, X.space ((-n).toNat + 2 + j)) :=
      ⟨fun q => (G q).pt 0 (hz q), Telescope.continuous_pt_comp G.continuous 0 hz⟩
    refine Eq.trans ?_ HomotopyGroup.one_def.symm
    exact Quotient.sound ⟨{
      toContinuousMap := d.curry
      map_zero_left := fun y => ContinuousMap.ext fun w => Telescope.pt_congr (h0 y w) 0 _
      map_one_left := fun y => ContinuousMap.ext fun w => Telescope.pt_congr (h1 y w) 0 _
      prop' := fun t y hy => ContinuousMap.ext fun w =>
        (Telescope.pt_congr (hb t y hy w) 0 _).trans
          (congrArg (fun f : C(K, X.space _) => f w) (δ.2 y hy)).symm }⟩
  | succ M ih =>
    intro j δ G h0 h1 hb hM
    have hc : Continuous fun q : (I × (Fin (n.toNat + 2 + j + 1) → I)) × K =>
        (q.1.2 0, G ((q.1.1, fun i => q.1.2 i.succ), q.2)) := by
      fun_prop
    refine (SequentialSpectrum.homotopyGroupOf_suspension n j (Quotient.mk' δ)).symm.trans
      (ih (j + 1) ((functionSpectrum X K).suspendLoop _ _ δ)
        ⟨_, continuous_step.comp hc⟩ ?_ ?_ ?_ ?_)
    · exact fun y w => (congrArg (step (y 0)) (h0 _ w)).trans (unit_structMap _ _).symm
    · exact fun y w => (congrArg (step (y 0)) (h1 _ w)).trans (step_base _)
    · rintro t y ⟨i, hi⟩ w
      change step (y 0) (G ((t, fun i => y i.succ), w)) = _
      induction i using Fin.cases with
      | zero =>
        rcases hi with h | h <;> rw [h]
        exacts [step_zero _, step_one _]
      | succ i => rw [hb t _ ⟨i, hi⟩]; exact step_base _
    · exact fun q => height_step_le _ (hM _)

/-- **The map to the replacement induces a weak equivalence on spectra of maps** from a compact
space. -/
theorem weakEquivalences_functionMap_toReplacement :
    SequentialSpectrum.weakEquivalences (functionMap (toReplacement X) K) := by
  refine fun n => ⟨(injective_iff_map_eq_one _).2 fun z hz => ?_, fun z => ?_⟩
  · obtain ⟨j, x, rfl⟩ := SequentialSpectrum.exists_homotopyGroupOf n z
    rw [SequentialSpectrum.Hom.homotopyGroupMap_of,
      SequentialSpectrum.homotopyGroupOf_eq_one_iff] at hz
    obtain ⟨l, hl, hz⟩ := hz
    rw [← SequentialSpectrum.Hom.mapHomotopyGroup_bonding] at hz
    rw [← (functionSpectrum X K).homotopyGroupOf_bonding n hl x]
    generalize (functionSpectrum X K).bonding n.toNat ((-n).toNat + 2) j l hl x = x' at hz ⊢
    induction x' using Quotient.inductionOn with
    | _ δ =>
      obtain ⟨H⟩ := Quotient.exact (hz.trans HomotopyGroup.one_def)
      let G : C((I × (Fin (n.toNat + 2 + l) → I)) × K, Telescope X ((-n).toNat + 2 + l)) :=
        ContinuousMap.uncurry H.toContinuousMap
      obtain ⟨M, hM⟩ := exists_nat_height_le G.continuous
      refine homotopyGroupOf_eq_one_of_deformation n M l δ G (fun y w => ?_) (fun y w => ?_)
        (fun t y hy w => ?_) hM
      · exact congrArg (fun f : C(K, Telescope X _) => f w) (H.apply_zero y)
      · exact congrArg (fun f : C(K, Telescope X _) => f w) (H.apply_one y)
      · exact congrArg (fun f : C(K, Telescope X _) => f w) ((H.eq_fst t hy).trans
          (((functionMap (toReplacement X) K).mapLoop _ δ).2 y hy))
  · obtain ⟨j, x, rfl⟩ := SequentialSpectrum.exists_homotopyGroupOf n z
    induction x using Quotient.inductionOn with
    | _ γ =>
      obtain ⟨M, hM⟩ := exists_nat_height_le (X := X) (n := (-n).toNat + 2 + j)
        (g := ContinuousMap.uncurry γ.1) (ContinuousMap.continuous _)
      exact exists_homotopyGroupMap_eq n M j γ fun y w => hM (y, w)

section Equivalence

open FoundationalLemmas.FixedPoints

/-- **Weak equivalences of spectra induce weak equivalences of the spectra of maps** from a compact
Euclidean neighbourhood retract. -/
theorem weakEquivalences_functionMap {X Y : SequentialSpectrum.{0}} {f : X ⟶ Y}
    (hf : SequentialSpectrum.weakEquivalences f) {K : Type} [TopologicalSpace K] [CompactSpace K]
    (hK : IsEuclideanNeighborhoodRetract K) :
    SequentialSpectrum.weakEquivalences (functionMap f K) := by
  have : T2Space K := by
    obtain ⟨d, e, he, -⟩ := hK
    exact he.t2Space
  refine SequentialSpectrum.weakEquivalences.of_postcomp _ (functionMap (toReplacement Y) K)
    weakEquivalences_functionMap_toReplacement ?_
  have e : functionMap f K ≫ functionMap (toReplacement Y) K =
      functionMap (toReplacement X) K ≫ functionMap (replacementMap f) K :=
    SequentialSpectrum.hom_ext fun n g => ContinuousMap.ext fun w =>
      congrArg (fun h : X ⟶ replacementObj Y => SequentialSpectrum.Hom.app h n _)
        (replacementUnit.naturality f)
  rw [e]
  refine MorphismProperty.comp_mem _ _ _ weakEquivalences_functionMap_toReplacement fun n =>
    bijective_homotopyGroupMap_of_levels _ n fun j => ?_
  have key : ∀ (k m : ℕ) [Nonempty (Fin m)],
      Function.Bijective ((functionMap (replacementMap f) K).mapHomotopyGroup k m) := by
    intro k m _
    let φ := SequentialSpectrum.Hom.app (replacementMap f) k
    have hbase : φ ((replacementObj X).base k) = (replacementObj Y).base k :=
      (replacementMap f).app_base k
    have hbij : ∀ (m : ℕ) [Nonempty (Fin m)],
        Function.Bijective (φ.onHomotopyGroup (Fin m) ((replacementObj X).base k)) := by
      intro m _
      have h := bijective_mapHomotopyGroup_of_weakEquivalences
        (bijective_suspensionHom_replacement X) (bijective_suspensionHom_replacement Y)
        (weakEquivalences_replacementMap hf) k m
      refine ⟨?_, ?_⟩
      · rintro ⟨p⟩ ⟨q⟩ hpq
        exact h.1 (Quotient.sound (Quotient.exact hpq :))
      · rintro ⟨q⟩
        obtain ⟨⟨p⟩, hp⟩ := h.2 ⟦⟨q.1, fun y hy => (q.2 y hy).trans hbase⟩⟧
        exact ⟨⟦p⟧, Quotient.sound (Quotient.exact hp :)⟩
    have h := bijective_onMaps_onHomotopyGroup hK hbij m
    refine ⟨?_, ?_⟩
    · rintro ⟨p⟩ ⟨q⟩ hpq
      exact h.1 (Quotient.sound (Quotient.exact hpq :))
    · rintro ⟨q⟩
      obtain ⟨⟨p⟩, hp⟩ := h.2 ⟦⟨q.1, fun y hy => (q.2 y hy).trans
        (ContinuousMap.ext fun _ => hbase.symm)⟩⟧
      exact ⟨⟦p⟧, Quotient.sound (Quotient.exact hp :)⟩
  exact key _ _

end Equivalence

end FurtherNotions
