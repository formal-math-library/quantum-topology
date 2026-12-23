/-
Cabling and the gluing of strands of chord diagrams.
-/
import Canon.Lemmas.StrandChord.GlueSlide

/-!
# Cabling and gluing

* `ChordAlgebra.pull_eq_glue_of_injective`: cabling along the partial inverse of a one-to-one map
  of strands is the gluing that moves every strand to its image.
* `ChordAlgebra.glue_pull_of_injective`, `ChordAlgebra.pull_glue_of_injective`: such a cabling
  before or after a gluing is absorbed by the gluing.
* The same for formal sums, in the namespace `CompletedChordAlgebra`.
-/

namespace StrandChord

namespace Diagram

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- Over a raw chord set, along the partial inverse `f` of a one-to-one map `e` of strands, lies
only the set with its strands moved by `e`. -/
theorem rawLifts_of_injective [Fintype κ] {e : ι → κ} {f : κ → Option ι}
    (hf : ∀ k i, f k = some i ↔ e i = k) (T : Finset (Sym2 (ι × ℕ))) :
    rawLifts f T = {T.image (Sym2.map (Prod.map e id))} := by
  have he : Function.Injective e := fun i j h =>
    Option.some_injective _ (((hf (e j) i).mpr h).symm.trans ((hf (e j) j).mpr rfl))
  have hcomp : ∀ c : Sym2 (ι × ℕ), Sym2.map (Prod.map f id) (Sym2.map (Prod.map e id) c) =
      Sym2.map (Prod.map some id) c := by
    intro c
    rw [Sym2.map_map]
    congr 1
    funext z
    exact Prod.ext ((hf _ _).mpr rfl) rfl
  have hmem : T.image (Sym2.map (Prod.map e id)) ∈ rawLifts f T := by
    rw [mem_rawLifts]
    refine ⟨Finset.card_image_of_injective _ (Sym2.map.injective
      (Function.Injective.prodMap he Function.injective_id)), ?_⟩
    rw [Finset.image_image]
    exact Finset.image_congr fun c _ => hcomp c
  ext S
  rw [Finset.mem_singleton]
  constructor
  · intro hS
    refine Finset.eq_of_subset_of_card_le (fun c hc => ?_) ?_
    · obtain ⟨d, hd, hdc⟩ := exists_of_mem_rawLifts f hS hc
      have key : ∀ (x : ι × ℕ) (u : κ × ℕ), Prod.map some id x = Prod.map f id u →
          u = Prod.map e id x := by
        intro x u hxu
        rw [Prod.ext_iff] at hxu
        exact Prod.ext ((hf _ _).mp hxu.1.symm).symm hxu.2.symm
      have hcd : c = Sym2.map (Prod.map e id) d := by
        induction c using Sym2.ind with
        | _ u v =>
          induction d using Sym2.ind with
          | _ x y =>
            rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at hdc
            rw [Sym2.map_mk]
            rcases hdc with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [key x u h1, key y v h2]
            · rw [key x v h1, key y u h2, Sym2.eq_swap]
      rw [hcd]
      exact Finset.mem_image_of_mem _ hd
    · rw [((mem_rawLifts f).mp hmem).1, ((mem_rawLifts f).mp hS).1]
  · rintro rfl
    exact hmem

end Diagram

namespace ChordAlgebra

open Diagram

variable {R : Type*} [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- Cabling along the partial inverse `f` of a one-to-one map `e` of strands is the gluing that
moves every strand `s` to the strand `e s`. -/
theorem pull_eq_glue_of_injective [Fintype κ] {e : ι → κ} {f : κ → Option ι}
    (hf : ∀ k i, f k = some i ↔ e i = k) (x : ChordAlgebra R ι) :
    pull R f x = glue R (fun s => (e s, 0)) (fun _ => false) x := by
  have he : Function.Injective e := fun i j h =>
    Option.some_injective _ (((hf (e j) i).mpr h).symm.trans ((hf (e j) j).mpr rfl))
  have he' : Function.Injective (fun s => (e s, 0)) := fun a b h => he (Prod.mk.inj h).1
  have key : (pull R f).toLinearMap = glue R (fun s => (e s, 0)) (fun _ => false) := by
    refine LinearMap.ext_on (span_range_of R) ?_
    rintro _ ⟨D, rfl⟩
    rw [AlgHom.toLinearMap_apply, pull_of, sum_map_lifts, rawLifts_of_injective hf,
      Finset.sum_singleton, glue_of R he', Diagram.glueSign_eq_one fun _ _ => rfl, one_smul]
    congr 4
    funext z
    refine Prod.ext rfl ?_
    show z.2 = 0 * (2 * D.degree) + if false = true then 2 * D.degree - 1 - z.2 else z.2
    rw [if_neg Bool.false_ne_true, Nat.zero_mul, Nat.zero_add]
  exact DFunLike.congr_fun key x

/-- Gluing after cabling along the partial inverse of a one-to-one map `e` of strands is the
gluing of the strands in the places of their images. -/
theorem glue_pull_of_injective [Fintype κ] {μ : Type*} [DecidableEq μ] {e : ι → κ}
    {f : κ → Option ι} (hf : ∀ k i, f k = some i ↔ e i = k) {p : κ → μ × ℕ}
    (hp : Function.Injective p) (r : κ → Bool) (x : ChordAlgebra R ι) :
    glue R p r (pull R f x) = glue R (fun s => p (e s)) (fun s => r (e s)) x := by
  have he : Function.Injective e := fun i j h =>
    Option.some_injective _ (((hf (e j) i).mpr h).symm.trans ((hf (e j) j).mpr rfl))
  have he' : Function.Injective (fun s => (e s, 0)) := fun a b h => he (Prod.mk.inj h).1
  rw [pull_eq_glue_of_injective hf]
  exact glue_glue R he' hp (fun _ => false) r (hp.comp he) (fun _ => rfl)
    (fun _ _ _ hlt => Or.inl hlt) (fun _ => (Bool.false_xor _).symm) x

/-- Cabling along the partial inverse of a one-to-one map `e` of strands after gluing is the
gluing into the images of the glued strands. -/
theorem pull_glue_of_injective {μ : Type*} [DecidableEq μ] [Fintype μ] {e : κ → μ}
    {f : μ → Option κ} (hf : ∀ k i, f k = some i ↔ e i = k) {p : ι → κ × ℕ}
    (hp : Function.Injective p) (r : ι → Bool) (x : ChordAlgebra R ι) :
    pull R f (glue R p r x) = glue R (fun s => (e (p s).1, (p s).2)) r x := by
  have he : Function.Injective e := fun i j h =>
    Option.some_injective _ (((hf (e j) i).mpr h).symm.trans ((hf (e j) j).mpr rfl))
  have he' : Function.Injective (fun s => (e s, 0)) := fun a b h => he (Prod.mk.inj h).1
  have hq : Function.Injective (fun s => (e (p s).1, (p s).2)) := fun a b h =>
    hp (Prod.ext (he (Prod.mk.inj h).1) (Prod.mk.inj h).2)
  rw [pull_eq_glue_of_injective hf]
  exact glue_glue R hp he' r (fun _ => false) hq (fun _ => rfl)
    (fun _ _ hab hlt => Or.inr ⟨he hab, hlt⟩) (fun _ => (Bool.xor_false _).symm) x

end ChordAlgebra

namespace CompletedChordAlgebra

variable {R : Type*} [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- Gluing after cabling a formal sum along the partial inverse of a one-to-one map `e` of
strands is the gluing of the strands in the places of their images. -/
theorem glue_pull_of_injective [Fintype κ] {μ : Type*} [DecidableEq μ] {e : ι → κ}
    {f : κ → Option ι} (hf : ∀ k i, f k = some i ↔ e i = k) {p : κ → μ × ℕ}
    (hp : Function.Injective p) (r : κ → Bool) (x : CompletedChordAlgebra R ι) :
    glue R p r (pull R f x) = glue R (fun s => p (e s)) (fun s => r (e s)) x := by
  apply GradedCompletion.ext
  intro d
  rw [component_glue, component_pull, component_glue,
    ChordAlgebra.glue_pull_of_injective hf hp]

/-- Cabling along the partial inverse of a one-to-one map `e` of strands after gluing a formal
sum is the gluing into the images of the glued strands. -/
theorem pull_glue_of_injective {μ : Type*} [DecidableEq μ] [Fintype μ] {e : κ → μ}
    {f : μ → Option κ} (hf : ∀ k i, f k = some i ↔ e i = k) {p : ι → κ × ℕ}
    (hp : Function.Injective p) (r : ι → Bool) (x : CompletedChordAlgebra R ι) :
    pull R f (glue R p r x) = glue R (fun s => (e (p s).1, (p s).2)) r x := by
  apply GradedCompletion.ext
  intro d
  rw [component_pull, component_glue, component_glue,
    ChordAlgebra.pull_glue_of_injective hf hp]

end CompletedChordAlgebra

end StrandChord
