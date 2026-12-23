/-
Gluing strands end to end commutes with cabling.
-/
import Canon.Lemmas.StrandChord.GlueAlgebra
import Canon.Lemmas.StrandChord.Sliding

/-!
# Gluing strands commutes with cabling

Let the strands `ι` be glued to the strands `κ`, and let the strands `κ'` be cabled over the
strands `κ` along `g`.  If the strands `ι'` are cabled over `ι` along `f` and glued to `κ'` in
such a way that every strand of `κ'` over a strand `k` of `κ` is built from copies of the pieces
of `k`, with the same numbers and turned in the same way, then gluing and then cabling is
cabling and then gluing (`ChordAlgebra.pull_glue`, `CompletedChordAlgebra.pull_glue`).
-/

namespace StrandChord

namespace Diagram

variable {ι κ ι' κ' : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ']

/-- The gluing of the diagram of a valid raw chord set with heights below `M`, in the
coordinates `gluePt` with `M` heights for every piece. -/
theorem glue_ofRaw_gluePt {U : Finset (Sym2 (ι × ℕ))} (hU : Raw.IsValid U) {p : ι → κ × ℕ}
    (hp : Function.Injective p) (r : ι → Bool) {M : ℕ} (hM : ∀ z ∈ Raw.points U, z.2 < M) :
    (ofRaw U).glue p r = ofRaw (U.image (Sym2.map (gluePt p r M))) := by
  refine glue_ofRaw hU hp r (fun _ _ => rfl) ?_ ?_
  · intro x hx y hy hs hlt
    exact (gluePt_lt_iff hp r (hM x hx) (hM y hy) hs).mpr (Or.inl hlt)
  · intro x hx y hy hxy hlt
    by_cases hr : r x.1 = true
    · rw [if_pos hr]
      refine (gluePt_lt_iff hp r (hM y hy) (hM x hx) (by rw [hxy])).mpr (Or.inr ⟨hxy.symm, ?_⟩)
      rw [← hxy, if_pos hr]
      exact hlt
    · rw [if_neg hr]
      refine (gluePt_lt_iff hp r (hM x hx) (hM y hy) (by rw [hxy])).mpr (Or.inr ⟨hxy, ?_⟩)
      rw [if_neg hr]
      exact hlt

section Lifts

variable [Fintype ι'] [Fintype κ'] {p : ι → κ × ℕ} {r : ι → Bool} {p' : ι' → κ' × ℕ}
  {r' : ι' → Bool} {f : ι' → Option ι} {g : κ' → Option κ}

omit [DecidableEq ι'] [DecidableEq κ'] in
/-- The strands of `ι'` over a strand `s` of `ι` correspond to the strands of `κ'` over the
glued strand of `s`. -/
theorem sum_fibre_eq {M₀ : Type*} [AddCommMonoid M₀] (hp' : Function.Injective p')
    (h1 : ∀ a s, f a = some s → g (p' a).1 = some (p s).1 ∧ (p' a).2 = (p s).2 ∧ r' a = r s)
    (h2 : ∀ s k, g k = some (p s).1 → ∃ a, f a = some s ∧ (p' a).1 = k) (s : ι)
    (Ψ : κ' → M₀) :
    ∑ a ∈ Finset.univ.filter (fun a => f a = some s), Ψ (p' a).1 =
      ∑ k ∈ Finset.univ.filter (fun k => g k = some (p s).1), Ψ k := by
  refine Finset.sum_bij (fun a _ => (p' a).1) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter] at ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h1 a s ha.2).1⟩
  · intro a ha b hb hab
    rw [Finset.mem_filter] at ha hb
    refine hp' (Prod.ext hab ?_)
    rw [(h1 a s ha.2).2.1, (h1 b s hb.2).2.1]
  · intro k hk
    rw [Finset.mem_filter] at hk
    obtain ⟨a, ha, hak⟩ := h2 s k hk.2
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, hak⟩
  · intro a _
    rfl

/-- The sets of chords over one glued chord are the glued sets of chords over the chord. -/
theorem sum_rawLifts_singleton_gluePt {M₀ : Type*} [AddCommMonoid M₀]
    (hp' : Function.Injective p')
    (h1 : ∀ a s, f a = some s → g (p' a).1 = some (p s).1 ∧ (p' a).2 = (p s).2 ∧ r' a = r s)
    (h2 : ∀ s k, g k = some (p s).1 → ∃ a, f a = some s ∧ (p' a).1 = k) (M : ℕ) {x y : ι × ℕ}
    (hxy : x ≠ y) (hG : gluePt p r M x ≠ gluePt p r M y)
    (F : Finset (Sym2 (κ' × ℕ)) → M₀) :
    ∑ S' ∈ rawLifts g {s(gluePt p r M x, gluePt p r M y)}, F S' =
      ∑ S ∈ rawLifts f {s(x, y)}, F (S.image (Sym2.map (gluePt p' r' M))) := by
  rw [sum_rawLifts_singleton g hG F,
    sum_rawLifts_singleton f hxy (fun S => F (S.image (Sym2.map (gluePt p' r' M))))]
  have key : ∀ (z : ι × ℕ) (a : ι'), f a = some z.1 →
      gluePt p' r' M (a, z.2) = ((p' a).1, (gluePt p r M z).2) := by
    intro z a ha
    obtain ⟨-, h12, h13⟩ := h1 a z.1 ha
    unfold gluePt
    simp only
    rw [h12, h13]
  have e : ∀ a ∈ Finset.univ.filter (fun a => f a = some x.1),
      ∀ b ∈ Finset.univ.filter (fun b => f b = some y.1),
      F (({s((a, x.2), (b, y.2))} : Finset (Sym2 (ι' × ℕ))).image
        (Sym2.map (gluePt p' r' M))) =
      F {s(((p' a).1, (gluePt p r M x).2), ((p' b).1, (gluePt p r M y).2))} := by
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    rw [Finset.image_singleton, Sym2.map_mk, key x a ha.2, key y b hb.2]
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => e a ha b hb]
  rw [sum_fibre_eq hp' h1 h2 x.1 (fun k₁ => ∑ b ∈ Finset.univ.filter (fun b => f b = some y.1),
    F {s((k₁, (gluePt p r M x).2), ((p' b).1, (gluePt p r M y).2))})]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  exact (sum_fibre_eq hp' h1 h2 y.1
    (fun k₂ => F {s((k₁, (gluePt p r M x).2), (k₂, (gluePt p r M y).2))})).symm

/-- The sets of chords over a glued raw chord set are the glued sets of chords over the raw
chord set. -/
theorem sum_rawLifts_image_gluePt {M₀ : Type*} [AddCommMonoid M₀] (hp' : Function.Injective p')
    (h1 : ∀ a s, f a = some s → g (p' a).1 = some (p s).1 ∧ (p' a).2 = (p s).2 ∧ r' a = r s)
    (h2 : ∀ s k, g k = some (p s).1 → ∃ a, f a = some s ∧ (p' a).1 = k) (M : ℕ)
    (T : Finset (Sym2 (ι × ℕ))) (hT : Raw.IsValid T)
    (hG : Set.InjOn (gluePt p r M) (Raw.points T : Set (ι × ℕ)))
    (F : Finset (Sym2 (κ' × ℕ)) → M₀) :
    ∑ S' ∈ rawLifts g (T.image (Sym2.map (gluePt p r M))), F S' =
      ∑ S ∈ rawLifts f T, F (S.image (Sym2.map (gluePt p' r' M))) := by
  induction T using Finset.induction_on generalizing F with
  | empty =>
    rw [Finset.image_empty, rawLifts_empty, rawLifts_empty, Finset.sum_singleton,
      Finset.sum_singleton, Finset.image_empty]
  | insert c T₀ hc ih =>
    have hT₀ : Raw.IsValid T₀ := hT.subset (Finset.subset_insert c T₀)
    have hsub : (Raw.points T₀ : Set (ι × ℕ)) ⊆ Raw.points (insert c T₀) := by
      intro z hz
      rw [Finset.mem_coe, Raw.points_insert]
      exact Finset.mem_union_right _ (Finset.mem_coe.mp hz)
    have hG₀ : Set.InjOn (gluePt p r M) (Raw.points T₀ : Set (ι × ℕ)) := hG.mono hsub
    have hdisj : Disjoint ({c} : Finset (Sym2 (ι × ℕ))) T₀ :=
      Finset.disjoint_singleton_left.mpr hc
    have hdisj' : Disjoint ({Sym2.map (gluePt p r M) c} : Finset (Sym2 (κ × ℕ)))
        (T₀.image (Sym2.map (gluePt p r M))) := by
      rw [Finset.disjoint_singleton_left]
      intro hmem
      obtain ⟨d, hd, hdc⟩ := Finset.mem_image.mp hmem
      have := Raw.map_injOn hG (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hd))
        (Finset.mem_coe.mpr (Finset.mem_insert_self c T₀)) hdc
      exact hc (this ▸ hd)
    rw [Finset.insert_eq, Finset.image_union, Finset.image_singleton,
      sum_rawLifts_union g hdisj' F,
      sum_rawLifts_union f hdisj (fun S => F (S.image (Sym2.map (gluePt p' r' M))))]
    have e1 : ∀ S₁' ∈ rawLifts g {Sym2.map (gluePt p r M) c},
        ∑ S₂' ∈ rawLifts g (T₀.image (Sym2.map (gluePt p r M))), F (S₁' ∪ S₂') =
        ∑ S₂ ∈ rawLifts f T₀, F (S₁' ∪ S₂.image (Sym2.map (gluePt p' r' M))) :=
      fun S₁' _ => ih hT₀ hG₀ (fun S₂' => F (S₁' ∪ S₂'))
    rw [Finset.sum_congr rfl e1]
    have hcT : c ∈ insert c T₀ := Finset.mem_insert_self c T₀
    induction c using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := fun e => hT.1 _ hcT (Sym2.mk_isDiag_iff.mpr e)
      have hx : x ∈ Raw.points (insert s(x, y) T₀) :=
        Raw.mem_points.mpr ⟨_, hcT, Sym2.mem_mk_left x y⟩
      have hy : y ∈ Raw.points (insert s(x, y) T₀) :=
        Raw.mem_points.mpr ⟨_, hcT, Sym2.mem_mk_right x y⟩
      have hGxy : gluePt p r M x ≠ gluePt p r M y := fun e =>
        hxy (hG (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) e)
      rw [Sym2.map_mk, sum_rawLifts_singleton_gluePt hp' h1 h2 M hxy hGxy
        (fun S₁' => ∑ S₂ ∈ rawLifts f T₀, F (S₁' ∪ S₂.image (Sym2.map (gluePt p' r' M))))]
      refine Finset.sum_congr rfl fun S₁ _ => Finset.sum_congr rfl fun S₂ _ => ?_
      rw [Finset.image_union]

omit [DecidableEq κ] [DecidableEq κ'] [Fintype κ'] in
/-- A set of chords lying over the chords of a diagram has the sign of the diagram under gluing,
when the strands over a strand are turned exactly when it is. -/
theorem glueSign_ofRaw_of_mem_rawLifts (h1 : ∀ a s, f a = some s → r' a = r s) {D : Diagram ι}
    {S : Finset (Sym2 (ι' × ℕ))} (hS : S ∈ rawLifts f D.chords) :
    glueSign r' (ofRaw S) = glueSign r D := by
  have hSv := isValid_of_mem_rawLifts f D.isValid_chords hS
  rw [glueSign_ofRaw hSv]
  unfold glueSign
  congr 1
  set ρ : Option ι × ℕ → Prop := fun q => q.1.elim false r = true with hρ
  have e1 : (Raw.points S).filter (fun z => r' z.1 = true) =
      (Raw.points S).filter (fun z => ρ (Prod.map f id z)) := by
    refine Finset.filter_congr fun z hz => ?_
    obtain ⟨j, hj, -⟩ := exists_of_mem_points_rawLifts f hS hz
    simp only [hρ, Prod.map_fst]
    rw [hj, h1 z.1 j hj]
    rfl
  have e2 : (Raw.points S).image (Prod.map f id) =
      (Raw.points D.chords).image (Prod.map some id) := by
    rw [← Raw.points_image, ← Raw.points_image, ((mem_rawLifts f).mp hS).2]
  have e3 : (Raw.points D.chords).filter (fun w => ρ (Prod.map some id w)) =
      (Raw.points D.chords).filter (fun w => r w.1 = true) :=
    Finset.filter_congr fun w _ => Iff.rfl
  have c1 : ((Raw.points S).filter (fun z => ρ (Prod.map f id z))).card =
      (((Raw.points S).image (Prod.map f id)).filter ρ).card := by
    rw [Finset.filter_image]
    refine (Finset.card_image_of_injOn
      ((injOn_points_of_mem_rawLifts f D.isValid_chords hS).mono ?_)).symm
    intro z hz
    exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).1
  have c2 : ((Raw.points D.chords).filter (fun w => ρ (Prod.map some id w))).card =
      (((Raw.points D.chords).image (Prod.map some id)).filter ρ).card := by
    rw [Finset.filter_image]
    exact (Finset.card_image_of_injective _ (some_id_injective (ι := ι))).symm
  rw [e1, ← e3, c1, c2, e2]

end Lifts

end Diagram

namespace ChordAlgebra

open Diagram

variable (R : Type*) [CommRing R] {ι κ ι' κ' : Type*} [DecidableEq ι] [DecidableEq κ]
  [DecidableEq ι'] [DecidableEq κ'] [Fintype ι'] [Fintype κ'] {p : ι → κ × ℕ} {r : ι → Bool}
  {p' : ι' → κ' × ℕ} {r' : ι' → Bool} {f : ι' → Option ι} {g : κ' → Option κ}

/-- Gluing and then cabling the class of a diagram is cabling and then gluing it. -/
theorem pull_glue_of (hp : Function.Injective p) (hp' : Function.Injective p')
    (h1 : ∀ a s, f a = some s → g (p' a).1 = some (p s).1 ∧ (p' a).2 = (p s).2 ∧ r' a = r s)
    (h2 : ∀ s k, g k = some (p s).1 → ∃ a, f a = some s ∧ (p' a).1 = k) (D : Diagram ι) :
    pull R g (glue R p r (of R ι D)) = glue R p' r' (pull R f (of R ι D)) := by
  have hU := isValid_image_gluePt hp r D
  have hG : Set.InjOn (gluePt p r (2 * D.degree)) (Raw.points D.chords : Set (ι × ℕ)) :=
    fun x hx y hy hxy =>
      gluePt_injOn hp r (snd_lt_two_mul_degree D hx) (snd_lt_two_mul_degree D hy) hxy
  rw [glue_of R hp, map_zsmul, pull_of, sum_map_lifts]
  show D.glueSign r • ∑ S' ∈ rawLifts g
      (ofRaw (D.chords.image (Sym2.map (gluePt p r (2 * D.degree))))).chords,
      of R κ' (ofRaw S') = _
  rw [sum_rawLifts_chords_ofRaw g hU (fun E => of R κ' E),
    sum_rawLifts_image_gluePt hp' h1 h2 (2 * D.degree) D.chords D.isValid_chords hG
      (fun S' => of R κ' (ofRaw S')),
    pull_of, sum_map_lifts, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hSv := isValid_of_mem_rawLifts f D.isValid_chords hS
  have hSM : ∀ z ∈ Raw.points S, z.2 < 2 * D.degree := by
    intro z hz
    obtain ⟨j, -, hj⟩ := exists_of_mem_points_rawLifts f hS hz
    exact snd_lt_two_mul_degree D hj
  rw [glue_of R hp', glue_ofRaw_gluePt hSv hp' r' hSM,
    glueSign_ofRaw_of_mem_rawLifts (fun a s ha => (h1 a s ha).2.2) hS]

/-- Gluing commutes with cabling: if every strand of `κ'` over a strand `k` of `κ` is built from
copies of the pieces of `k`, with the same numbers and turned in the same way, then gluing and
then cabling along `g` is cabling along `f` and then gluing. -/
theorem pull_glue (hp : Function.Injective p) (hp' : Function.Injective p')
    (h1 : ∀ a s, f a = some s → g (p' a).1 = some (p s).1 ∧ (p' a).2 = (p s).2 ∧ r' a = r s)
    (h2 : ∀ s k, g k = some (p s).1 → ∃ a, f a = some s ∧ (p' a).1 = k)
    (x : ChordAlgebra R ι) : pull R g (glue R p r x) = glue R p' r' (pull R f x) := by
  have key : (pull R g).toLinearMap ∘ₗ glue R p r = glue R p' r' ∘ₗ (pull R f).toLinearMap := by
    refine LinearMap.ext_on (span_range_of R) ?_
    rintro _ ⟨D, rfl⟩
    exact pull_glue_of R hp hp' h1 h2 D
  exact DFunLike.congr_fun key x

end ChordAlgebra

namespace CompletedChordAlgebra

variable (R : Type*) [CommRing R] {ι κ ι' κ' : Type*} [DecidableEq ι] [DecidableEq κ]
  [DecidableEq ι'] [DecidableEq κ'] [Fintype ι'] [Fintype κ'] {p : ι → κ × ℕ} {r : ι → Bool}
  {p' : ι' → κ' × ℕ} {r' : ι' → Bool} {f : ι' → Option ι} {g : κ' → Option κ}

/-- Gluing commutes with cabling, on the completed algebras. -/
theorem pull_glue (hp : Function.Injective p) (hp' : Function.Injective p')
    (h1 : ∀ a s, f a = some s → g (p' a).1 = some (p s).1 ∧ (p' a).2 = (p s).2 ∧ r' a = r s)
    (h2 : ∀ s k, g k = some (p s).1 → ∃ a, f a = some s ∧ (p' a).1 = k)
    (x : CompletedChordAlgebra R ι) : pull R g (glue R p r x) = glue R p' r' (pull R f x) := by
  apply GradedCompletion.ext
  intro d
  rw [component_pull, component_glue, component_glue, component_pull]
  exact ChordAlgebra.pull_glue R hp hp' h1 h2 _

end CompletedChordAlgebra

end StrandChord
