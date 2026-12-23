/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.Lift
import Canon.Lemmas.Skein.SLnCut.FramedPoints
import Canon.Skein.SLn.Splitting

/-!
# The lifts of a web along a cut map

Let `pr : S₀ → S` cut the surface `S` along `A` (`Skein.IsCutMap`).  All lifts of a web `W` of `S`
have the same oriented framed points and vertices, so they differ in the states over `A` only: if
there is one lift, the lifts correspond to the functions from the finitely many crossings of `W`
with `A` to the states.  A family of drawings of `S₀` between the preimages of two webs makes
their sums over lifts equal, for every function on webs that is constant on deformations.

## Main statements

* `Skein.IsCutMap.finite_crossings`, `Skein.IsCutMap.finite_lifts`.
* `Skein.IsCutMap.exists_liftsEquiv`: lifts and functions on crossings.
* `Skein.IsCutMap.finsum_lifts_eq_of_family`: families of drawings.
-/

open scoped Manifold ContDiff
open Set

universe u

noncomputable section

namespace Skein

namespace FramedWeb

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n nC nE : ℕ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {W : FramedWeb I S n}

/-- The crossings of a web with a subset of the surface: its points over the subset. -/
def crossings (A : Set S) (W : FramedWeb I S n) : Set (S × ℝ) :=
  {p ∈ W.carrier | p.1 ∈ A}

/-- The points of a parametrised web are those of its circles and edges. -/
theorem mem_carrier_iff_of_frames_eq (h : W.frames = webFrames c e) {p : S × ℝ} :
    p ∈ W.carrier ↔ (∃ i t, (c i t).proj = p) ∨ ∃ j, ∃ t ∈ Icc (0 : ℝ) 1, (e j t).proj = p := by
  rw [carrier, h]
  constructor
  · rintro ⟨x, hx | hx, rfl⟩ <;> obtain ⟨i, t, ht, a, b, d, -, -, rfl⟩ := mem_iUnion.1 hx
    · exact Or.inl ⟨i, t, rfl⟩
    · exact Or.inr ⟨i, t, ht, rfl⟩
  · rintro (⟨i, t, rfl⟩ | ⟨j, t, ht, rfl⟩)
    · exact ⟨_, Or.inl (mem_iUnion.2 ⟨i, t, mem_univ t, 1, 1, 0, one_pos, one_pos, rfl⟩), rfl⟩
    · exact ⟨_, Or.inr (mem_iUnion.2 ⟨j, t, ht, 1, 1, 0, one_pos, one_pos, rfl⟩), rfl⟩

/-- The end of an edge is a point of the web. -/
theorem endFrame_mem_carrier (h : W.frames = webFrames c e) (x : Fin nE × Bool) :
    (endFrame e x).proj ∈ W.carrier := by
  obtain ⟨j, b⟩ := x
  refine (mem_carrier_iff_of_frames_eq h).2 (Or.inr ⟨j, endTime b, ?_, rfl⟩)
  cases b <;> simp [endTime]

/-- The points of a web over the boundary are ends of edges. -/
theorem exists_endFrame_eq (hp : IsWebParam n c e) (h : W.frames = webFrames c e) {p : S × ℝ}
    (hpW : p ∈ W.carrier) (hb : p.1 ∈ I.boundary S) : ∃ x, (endFrame e x).proj = p := by
  have hdis := Set.disjoint_left.1 (I.disjoint_interior_boundary (M := S))
  rcases (mem_carrier_iff_of_frames_eq h).1 hpW with ⟨i, t, rfl⟩ | ⟨j, t, ht, rfl⟩
  · exact absurd hb (hdis ((hp.1 i).2.2 t))
  · rcases eq_or_lt_of_le ht.1 with h0 | h0
    · exact ⟨(j, false), by simp [endFrame, endTime, ← h0]⟩
    · rcases eq_or_lt_of_le ht.2 with h1 | h1
      · exact ⟨(j, true), by simp [endFrame, endTime, h1]⟩
      · exact absurd hb (hdis ((hp.2.1 j).2 t ⟨h0, h1⟩))

/-- A web has finitely many points over the boundary. -/
theorem finite_carrier_boundary (W : FramedWeb I S n) :
    {p ∈ W.carrier | p.1 ∈ I.boundary S}.Finite := by
  obtain ⟨nC, nE, c, e, s, hp, hf, -⟩ := W.exists_param
  exact (Set.finite_range fun x => (endFrame e x).proj).subset fun p hpb =>
    exists_endFrame_eq hp hf hpb.1 hpb.2

/-- The end points with a state are points of the web over the boundary. -/
theorem states_subset (W : FramedWeb I S n) {k : Fin n} {p : S × ℝ} (hp : p ∈ W.states k) :
    p ∈ W.carrier ∧ p.1 ∈ I.boundary S := by
  obtain ⟨nC, nE, c, e, s, -, hf, -, hs⟩ := W.exists_param
  rw [hs] at hp
  obtain ⟨hb, x, rfl, -⟩ := hp
  exact ⟨endFrame_mem_carrier hf x, hb⟩

/-- A point of a web over the boundary has exactly one state. -/
theorem existsUnique_states (W : FramedWeb I S n) {p : S × ℝ} (hpW : p ∈ W.carrier)
    (hb : p.1 ∈ I.boundary S) : ∃! k, p ∈ W.states k := by
  obtain ⟨nC, nE, c, e, s, hp, hf, -, hs⟩ := W.exists_param
  obtain ⟨x, rfl⟩ := exists_endFrame_eq hp hf hpW hb
  refine ⟨s x.1 x.2, by rw [hs]; exact ⟨hb, x, rfl, rfl⟩, fun k hk => ?_⟩
  rw [hs] at hk
  obtain ⟨-, y, hy, rfl⟩ := hk
  have hyb : (endFrame e y).proj.1 ∈ I.boundary S := by rw [hy]; exact hb
  rw [hp.2.2.2.2.2.2.1 y x hyb hb (by rw [hy]) (by rw [hy])]

/-- A parametrised web with an end in the interior has a valency, so there is a state. -/
theorem nonempty_fin_of_end (hp : IsWebParam n c e) {x : Fin nE × Bool}
    (hx : (endFrame e x).proj.1 ∉ I.boundary S) : Nonempty (Fin n) := by
  have hi : (endFrame e x).proj.1 ∈ I.interior S :=
    (I.isInteriorPoint_or_isBoundaryPoint _).resolve_right hx
  have h := (hp.2.2.2.2.2.2.2 x hi).1
  refine ⟨⟨0, h ▸ (Set.ncard_pos (Set.toFinite _)).2 ⟨x, rfl⟩⟩⟩

/-- The web with other states at its end points. -/
theorem exists_withStates (W : FramedWeb I S n) {T : Fin n → Set (S × ℝ)}
    (hT : ∀ k, ∀ p ∈ T k, p ∈ W.carrier ∧ p.1 ∈ I.boundary S)
    (hTu : ∀ p ∈ W.carrier, p.1 ∈ I.boundary S → ∃! k, p ∈ T k) :
    ∃ W' : FramedWeb I S n, W'.frames = W.frames ∧ W'.vertices = W.vertices ∧ W'.states = T := by
  classical
  obtain ⟨nC, nE, c, e, s, hp, hf, hv, -⟩ := W.exists_param
  set s' : Fin nE → Bool → Fin n := fun j b =>
    if h : (endFrame e (j, b)).proj.1 ∈ I.boundary S
    then (hTu _ (endFrame_mem_carrier hf (j, b)) h).choose else s j b with hs'
  have hspec : ∀ x k, (endFrame e x).proj.1 ∈ I.boundary S →
      ((endFrame e x).proj ∈ T k ↔ s' x.1 x.2 = k) := by
    rintro ⟨j, b⟩ k hb
    have h := (hTu _ (endFrame_mem_carrier hf (j, b)) hb).choose_spec
    simp only [hs', dif_pos hb]
    exact ⟨fun hk => (h.2 k hk).symm, fun hk => hk ▸ h.1⟩
  have hTs : T = webStates e s' := by
    funext k
    ext p
    constructor
    · intro hk
      obtain ⟨hpW, hb⟩ := hT k p hk
      obtain ⟨x, rfl⟩ := exists_endFrame_eq hp hf hpW hb
      exact ⟨hb, x, rfl, (hspec x k hb).1 hk⟩
    · rintro ⟨hb, x, rfl, hk⟩
      exact (hspec x k hb).2 hk
  exact ⟨⟨W.frames, W.vertices, T, nC, nE, c, e, s', hp, hf, hv, hTs⟩, rfl, rfl, rfl⟩

end Basic

end FramedWeb

namespace IsCutMap

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {pr : S₀ → S} {A : Set S} {n : ℕ}
  {W W' : FramedWeb (𝓡∂ 2) S n} {W₀ W₁ : FramedWeb (𝓡∂ 2) S₀ n}

omit [IsManifold (𝓡∂ 2) ∞ S₀] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The differential of the thickened cut map is bijective at every point. -/
theorem bijective_mfderiv_prodMap (hj : IsCutMap pr A) (p : S₀ × ℝ) :
    Function.Bijective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map pr (id : ℝ → ℝ)) p) := by
  set L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map pr (id : ℝ → ℝ)) p
  have h : Function.Injective L := hj.injective_mfderiv_prodMap p
  exact ⟨h, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 h⟩

/-- If the oriented framed points of a web are the preimages of those of another, so are its
points. -/
theorem mem_carrier_iff_of_frames_eq_preimage (hj : IsCutMap pr A)
    (h : W₀.frames = tangentPairMap (Prod.map pr (id : ℝ → ℝ)) ⁻¹' W.frames) {p : S₀ × ℝ} :
    p ∈ W₀.carrier ↔ Prod.map pr id p ∈ W.carrier := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [h] at hx
    exact ⟨_, hx, rfl⟩
  · rintro ⟨⟨q, v, w⟩, hy, hq⟩
    obtain rfl : q = Prod.map pr id p := hq
    obtain ⟨v', hv'⟩ := (hj.bijective_mfderiv_prodMap p).2 v
    obtain ⟨w', hw'⟩ := (hj.bijective_mfderiv_prodMap p).2 w
    refine ⟨⟨p, v', w'⟩, ?_, rfl⟩
    rw [h]
    show tangentPairMap (Prod.map pr (id : ℝ → ℝ)) ⟨p, v', w'⟩ ∈ W.frames
    simp only [tangentPairMap, hv', hw']
    exact hy

/-- The points of a lift are the preimages of those of the web. -/
theorem mem_carrier_of_mem_lifts (hj : IsCutMap pr A) (h : W₀ ∈ W.lifts pr) {p : S₀ × ℝ} :
    p ∈ W₀.carrier ↔ Prod.map pr id p ∈ W.carrier :=
  hj.mem_carrier_iff_of_frames_eq_preimage h.1

/-- A web with a lift has finitely many crossings. -/
theorem finite_crossings (hj : IsCutMap pr A) (hW : (W.lifts pr).Nonempty) :
    (W.crossings A).Finite := by
  obtain ⟨W₀, h⟩ := hW
  refine (W₀.finite_carrier_boundary.image (Prod.map pr id)).subset ?_
  rintro ⟨z, t⟩ ⟨hqW, hqA⟩
  obtain ⟨y, rfl⟩ := hj.surjective z
  exact ⟨(y, t), ⟨(hj.mem_carrier_of_mem_lifts h).2 hqW, (hj.mem_boundary_iff y).2 (Or.inr hqA)⟩,
    rfl⟩

/-- **The lifts of a web are the choices of states at its crossings.**  If the web has a lift,
there is exactly one lift for each function from the crossings to the states, in which every
point over a crossing has the state of the crossing. -/
theorem exists_liftsEquiv (hj : IsCutMap pr A) (hW : (W.lifts pr).Nonempty) :
    ∃ L : (W.crossings A → Fin n) ≃ W.lifts pr, ∀ σ k (p : S₀ × ℝ), pr p.1 ∈ A →
      (p ∈ (L σ).1.states k ↔ ∃ h : Prod.map pr id p ∈ W.crossings A, σ ⟨_, h⟩ = k) := by
  obtain ⟨W₀, h₀⟩ := hW
  have hdis := Set.disjoint_left.1 hj.disjoint_wall_boundary
  -- the lift of a choice of states
  have hex : ∀ σ : W.crossings A → Fin n, ∃ W₁ ∈ W.lifts pr, ∀ k (p : S₀ × ℝ), pr p.1 ∈ A →
      (p ∈ W₁.states k ↔ ∃ h : Prod.map pr id p ∈ W.crossings A, σ ⟨_, h⟩ = k) := by
    intro σ
    set T : Fin n → Set (S₀ × ℝ) := fun k => {p |
      (pr p.1 ∈ (𝓡∂ 2).boundary S ∧ Prod.map pr id p ∈ W.states k) ∨
        ∃ h : Prod.map pr id p ∈ W.crossings A, σ ⟨_, h⟩ = k} with hT
    have hTsub : ∀ k, ∀ p ∈ T k, p ∈ W₀.carrier ∧ p.1 ∈ (𝓡∂ 2).boundary S₀ := by
      rintro k p (⟨hb, hk⟩ | ⟨hc, -⟩)
      · exact ⟨(hj.mem_carrier_of_mem_lifts h₀).2 (W.states_subset hk).1, hj.mem_boundary _ hb⟩
      · exact ⟨(hj.mem_carrier_of_mem_lifts h₀).2 hc.1,
          (hj.mem_boundary_iff _).2 (Or.inr hc.2)⟩
    have hTu : ∀ p ∈ W₀.carrier, p.1 ∈ (𝓡∂ 2).boundary S₀ → ∃! k, p ∈ T k := by
      intro p hp hb
      have hpW := (hj.mem_carrier_of_mem_lifts h₀).1 hp
      rcases (hj.mem_boundary_iff _).1 hb with hb' | hA
      · obtain ⟨k, hk, hku⟩ := W.existsUnique_states hpW hb'
        refine ⟨k, Or.inl ⟨hb', hk⟩, ?_⟩
        rintro k' (⟨-, hk'⟩ | ⟨hc, -⟩)
        · exact hku k' hk'
        · exact absurd hb' (hdis hc.2)
      · have hc : Prod.map pr id p ∈ W.crossings A := ⟨hpW, hA⟩
        refine ⟨σ ⟨_, hc⟩, Or.inr ⟨hc, rfl⟩, ?_⟩
        rintro k' (⟨hb', -⟩ | ⟨_, hk'⟩)
        · exact absurd hb' (hdis hA)
        · exact hk'.symm
    obtain ⟨W₁, hf, hv, hs⟩ := W₀.exists_withStates hTsub hTu
    refine ⟨W₁, ⟨hf.trans h₀.1, hv.trans h₀.2.1, fun k p hb => ?_, fun k x y t hxy => ?_⟩,
      fun k p hA => ?_⟩
    · rw [hs]
      refine ⟨?_, fun hk => Or.inl ⟨hb, hk⟩⟩
      rintro (⟨-, hk⟩ | ⟨hc, -⟩)
      · exact hk
      · exact absurd hb (hdis hc.2)
    · simp only [hs, hT, mem_ofPred_eq, Prod.map_apply, hxy]
    · rw [hs]
      refine ⟨?_, Or.inr⟩
      rintro (⟨hb, -⟩ | hk)
      · exact absurd hb (hdis hA)
      · exact hk
  choose W₁ hW₁ hW₁s using hex
  have hpre : ∀ q : W.crossings A, ∃ p : S₀ × ℝ, Prod.map pr id p = q.1 := fun q => by
    obtain ⟨y, hy⟩ := hj.surjective q.1.1
    exact ⟨(y, q.1.2), Prod.ext hy rfl⟩
  choose pre hpre using hpre
  have hpreA : ∀ q, pr (pre q).1 ∈ A := fun q => by
    rw [show pr (pre q).1 = (Prod.map pr id (pre q)).1 from rfl, hpre q]
    exact q.2.2
  refine ⟨Equiv.ofBijective (fun σ => (⟨W₁ σ, hW₁ σ⟩ : W.lifts pr)) ⟨?_, ?_⟩,
    fun σ k p hA => hW₁s σ k p hA⟩
  · intro σ σ' he
    have he' : W₁ σ = W₁ σ' := congrArg Subtype.val he
    funext q
    have hq : Prod.map pr id (pre q) ∈ W.crossings A := by rw [hpre q]; exact q.2
    have h1 := (hW₁s σ (σ q) (pre q) (hpreA q)).2
      ⟨hq, congrArg σ (Subtype.ext (hpre q))⟩
    rw [he'] at h1
    obtain ⟨_, h2⟩ := (hW₁s σ' (σ q) (pre q) (hpreA q)).1 h1
    rw [← h2]
    exact congrArg σ' (Subtype.ext (hpre q))
  · rintro ⟨V, hV⟩
    have hst : ∀ q, ∃! k, pre q ∈ V.states k := fun q =>
      V.existsUnique_states ((hj.mem_carrier_of_mem_lifts hV).2 (by rw [hpre q]; exact q.2.1))
        ((hj.mem_boundary_iff _).2 (Or.inr (hpreA q)))
    choose σ hσ hσu using hst
    refine ⟨σ, Subtype.ext (FramedWeb.ext ((hW₁ σ).1.trans hV.1.symm)
      ((hW₁ σ).2.1.trans hV.2.1.symm) ?_)⟩
    funext k
    ext p
    by_cases hA : pr p.1 ∈ A
    · rw [hW₁s σ k p hA]
      constructor
      · rintro ⟨hc, rfl⟩
        have h1 := hpre ⟨_, hc⟩
        have h1a : pr (pre ⟨_, hc⟩).1 = pr p.1 := congrArg Prod.fst h1
        have h1b : (pre ⟨_, hc⟩).2 = p.2 := congrArg (fun z : S × ℝ => z.2) h1
        have h2 := hσ ⟨_, hc⟩
        rw [show pre ⟨_, hc⟩ = ((pre ⟨_, hc⟩).1, p.2) from Prod.ext rfl h1b] at h2
        exact (hV.2.2.2 _ _ p.1 p.2 h1a).1 h2
      · intro hk
        have hc : Prod.map pr id p ∈ W.crossings A :=
          ⟨(hj.mem_carrier_of_mem_lifts hV).1 (V.states_subset hk).1, hA⟩
        have h1 := hpre ⟨_, hc⟩
        have h1a : pr p.1 = pr (pre ⟨_, hc⟩).1 := (congrArg Prod.fst h1).symm
        have h1b : (pre ⟨_, hc⟩).2 = p.2 := congrArg (fun z : S × ℝ => z.2) h1
        refine ⟨hc, (hσu _ k ?_).symm⟩
        rw [show pre ⟨_, hc⟩ = ((pre ⟨_, hc⟩).1, p.2) from Prod.ext rfl h1b]
        exact (hV.2.2.2 k p.1 (pre ⟨_, hc⟩).1 p.2 h1a).1 hk
    · by_cases hb : pr p.1 ∈ (𝓡∂ 2).boundary S
      · exact ((hW₁ σ).2.2.1 k p hb).trans (hV.2.2.1 k p hb).symm
      · refine ⟨fun hk => ?_, fun hk => ?_⟩ <;>
          exact absurd ((hj.mem_boundary_iff _).1 (FramedWeb.states_subset _ hk).2)
            (not_or.2 ⟨hb, hA⟩)

/-- A web has finitely many lifts. -/
theorem finite_lifts (hj : IsCutMap pr A) (W : FramedWeb (𝓡∂ 2) S n) : (W.lifts pr).Finite := by
  rcases (W.lifts pr).eq_empty_or_nonempty with h | h
  · rw [h]
    exact finite_empty
  · obtain ⟨L, -⟩ := hj.exists_liftsEquiv h
    have := (hj.finite_crossings h).to_subtype
    exact Set.finite_coe_iff.1 (Finite.of_equiv _ L)

/-- **The sum over lifts along a family of drawings upstairs.**  Let a family of parametrised
webs of `S₀` begin with the preimage of `W` and end with that of `W'`, let an end be over `A`,
respectively over the boundary of `S`, at the end of the family as at the beginning, with the same
state in the latter case, and let two ends over `A` be glued at the end as at the beginning.  Then
the sums over the lifts of `W` and of `W'` agree for every function constant on deformations. -/
theorem finsum_lifts_eq_of_family (hj : IsCutMap pr A) {nC nE : ℕ}
    {c : ℝ → Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ)}
    {e : ℝ → Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ)}
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ => (c p.1 i p.2).proj) ∧ Continuous fun p : ℝ × ℝ => c p.1 i p.2)
    (he : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ => (e p.1 j p.2).proj) (univ ×ˢ Icc 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => e p.1 j p.2) (univ ×ˢ Icc 0 1))
    (hce : ∀ u ∈ Icc (0 : ℝ) 1, IsWebParam n (c u) (e u))
    (hf : webFrames (c 0) (e 0) = tangentPairMap (Prod.map pr (id : ℝ → ℝ)) ⁻¹' W.frames)
    (hf' : webFrames (c 1) (e 1) = tangentPairMap (Prod.map pr (id : ℝ → ℝ)) ⁻¹' W'.frames)
    (hv : webVertices (e 0) = Prod.map pr id ⁻¹' W.vertices)
    (hv' : webVertices (e 1) = Prod.map pr id ⁻¹' W'.vertices)
    (hA : ∀ x, pr (endFrame (e 1) x).proj.1 ∈ A ↔ pr (endFrame (e 0) x).proj.1 ∈ A)
    (hb : ∀ x, pr (endFrame (e 1) x).proj.1 ∈ (𝓡∂ 2).boundary S ↔
      pr (endFrame (e 0) x).proj.1 ∈ (𝓡∂ 2).boundary S)
    (hst : ∀ x k, pr (endFrame (e 0) x).proj.1 ∈ (𝓡∂ 2).boundary S →
      (Prod.map pr id (endFrame (e 0) x).proj ∈ W.states k ↔
        Prod.map pr id (endFrame (e 1) x).proj ∈ W'.states k))
    (hglue : ∀ x y, pr (endFrame (e 0) x).proj.1 ∈ A → pr (endFrame (e 0) y).proj.1 ∈ A →
      (Prod.map pr id (endFrame (e 0) x).proj = Prod.map pr id (endFrame (e 0) y).proj ↔
        Prod.map pr id (endFrame (e 1) x).proj = Prod.map pr id (endFrame (e 1) y).proj))
    (hW : (W.lifts pr).Nonempty) (hW' : (W'.lifts pr).Nonempty)
    {M : Type*} [AddCommMonoid M] (f : FramedWeb (𝓡∂ 2) S₀ n → M)
    (hfun : ∀ V V' : FramedWeb (𝓡∂ 2) S₀ n, V.Deformation V' → f V = f V') :
    ∑ᶠ V ∈ W.lifts pr, f V = ∑ᶠ V ∈ W'.lifts pr, f V := by
  classical
  obtain ⟨L, hL⟩ := hj.exists_liftsEquiv hW
  obtain ⟨L', hL'⟩ := hj.exists_liftsEquiv hW'
  -- the carriers of the preimages
  have hf₀ : ∀ V ∈ W.lifts pr, V.frames = webFrames (c 0) (e 0) := fun V hV => hV.1.trans hf.symm
  have hf₁ : ∀ V ∈ W'.lifts pr, V.frames = webFrames (c 1) (e 1) :=
    fun V hV => hV.1.trans hf'.symm
  obtain ⟨V₀, hV₀⟩ := id hW
  obtain ⟨V₁, hV₁⟩ := id hW'
  have hend₀ : ∀ x, pr (endFrame (e 0) x).proj.1 ∈ A →
      Prod.map pr id (endFrame (e 0) x).proj ∈ W.crossings A := fun x hx =>
    ⟨(hj.mem_carrier_of_mem_lifts hV₀).1 (FramedWeb.endFrame_mem_carrier (hf₀ _ hV₀) x), hx⟩
  have hend₁ : ∀ x, pr (endFrame (e 1) x).proj.1 ∈ A →
      Prod.map pr id (endFrame (e 1) x).proj ∈ W'.crossings A := fun x hx =>
    ⟨(hj.mem_carrier_of_mem_lifts hV₁).1 (FramedWeb.endFrame_mem_carrier (hf₁ _ hV₁) x), hx⟩
  have hcov₀ : ∀ q : W.crossings A, ∃ x, Prod.map pr id (endFrame (e 0) x).proj = q.1 := by
    rintro ⟨⟨z, t⟩, hq, hqA⟩
    obtain ⟨y, rfl⟩ := hj.surjective z
    obtain ⟨x, hx⟩ := FramedWeb.exists_endFrame_eq (hce 0 ⟨le_rfl, zero_le_one⟩) (hf₀ _ hV₀)
      (p := (y, t)) ((hj.mem_carrier_of_mem_lifts hV₀).2 hq)
      ((hj.mem_boundary_iff y).2 (Or.inr hqA))
    exact ⟨x, by rw [hx]; rfl⟩
  have hcov₁ : ∀ q : W'.crossings A, ∃ x, Prod.map pr id (endFrame (e 1) x).proj = q.1 := by
    rintro ⟨⟨z, t⟩, hq, hqA⟩
    obtain ⟨y, rfl⟩ := hj.surjective z
    obtain ⟨x, hx⟩ := FramedWeb.exists_endFrame_eq (hce 1 ⟨zero_le_one, le_rfl⟩) (hf₁ _ hV₁)
      (p := (y, t)) ((hj.mem_carrier_of_mem_lifts hV₁).2 hq)
      ((hj.mem_boundary_iff y).2 (Or.inr hqA))
    exact ⟨x, by rw [hx]; rfl⟩
  choose r₀ hr₀ using hcov₀
  choose r₁ hr₁ using hcov₁
  have hrA₀ : ∀ q, pr (endFrame (e 0) (r₀ q)).proj.1 ∈ A := fun q => by
    show (Prod.map pr id (endFrame (e 0) (r₀ q)).proj).1 ∈ A
    rw [hr₀ q]
    exact q.2.2
  have hrA₁ : ∀ q, pr (endFrame (e 0) (r₁ q)).proj.1 ∈ A := fun q => by
    refine (hA _).1 ?_
    show (Prod.map pr id (endFrame (e 1) (r₁ q)).proj).1 ∈ A
    rw [hr₁ q]
    exact q.2.2
  -- the crossings correspond
  let Φ : W.crossings A ≃ W'.crossings A :=
    { toFun := fun q => ⟨_, hend₁ (r₀ q) ((hA _).2 (hrA₀ q))⟩
      invFun := fun q => ⟨_, hend₀ (r₁ q) (hrA₁ q)⟩
      left_inv := fun q => Subtype.ext <| ((hglue _ _ (hrA₁ _) (hrA₀ q)).2 (hr₁ _)).trans (hr₀ q)
      right_inv := fun q => Subtype.ext <|
        ((hglue _ _ (hrA₀ _) (hrA₁ q)).1 (hr₀ _)).trans (hr₁ q) }
  have hΦ : ∀ x (h : pr (endFrame (e 0) x).proj.1 ∈ A),
      Φ ⟨_, hend₀ x h⟩ = ⟨_, hend₁ x ((hA x).2 h)⟩ := fun x h =>
    Subtype.ext ((hglue _ _ (hrA₀ _) h).1 (hr₀ _))
  -- corresponding lifts are deformations of each other
  have key : ∀ σ : W.crossings A → Fin n,
      f (L σ).1 = f (L' (σ ∘ Φ.symm)).1 := by
    intro σ
    set V := (L σ).1 with hVdef
    set V' := (L' (σ ∘ Φ.symm)).1 with hV'def
    have hV : V ∈ W.lifts pr := (L σ).2
    have hV' : V' ∈ W'.lifts pr := (L' (σ ∘ Φ.symm)).2
    refine hfun V V' ?_
    have hstate : ∀ x k, (endFrame (e 0) x).proj.1 ∈ (𝓡∂ 2).boundary S₀ →
        ((endFrame (e 0) x).proj ∈ V.states k ↔ (endFrame (e 1) x).proj ∈ V'.states k) := by
      intro x k hx
      rcases (hj.mem_boundary_iff _).1 hx with hxb | hxA
      · exact ((hV.2.2.1 k _ hxb).trans (hst x k hxb)).trans
          (hV'.2.2.1 k _ ((hb x).2 hxb)).symm
      · rw [hVdef, hV'def, hL σ k _ hxA, hL' _ k _ ((hA x).2 hxA)]
        have h1 : (σ ∘ Φ.symm) ⟨_, hend₁ x ((hA x).2 hxA)⟩ = σ ⟨_, hend₀ x hxA⟩ := by
          rw [← hΦ x hxA, Function.comp_apply, Φ.symm_apply_apply]
        exact ⟨fun ⟨_, hk⟩ => ⟨_, h1.trans hk⟩, fun ⟨_, hk⟩ => ⟨_, h1.symm.trans hk⟩⟩
    have hbd : ∀ x, (endFrame (e 1) x).proj.1 ∈ (𝓡∂ 2).boundary S₀ ↔
        (endFrame (e 0) x).proj.1 ∈ (𝓡∂ 2).boundary S₀ := fun x => by
      rw [hj.mem_boundary_iff, hj.mem_boundary_iff, hA x, hb x]
    have hn : ∀ x, (endFrame (e 0) x).proj.1 ∈ (𝓡∂ 2).boundary S₀ →
        ∃! k, (endFrame (e 0) x).proj ∈ V.states k := fun x hx =>
      V.existsUnique_states (FramedWeb.endFrame_mem_carrier (hf₀ V hV) x) hx
    have hdef : ∀ x, ∃ k, (endFrame (e 0) x).proj.1 ∈ (𝓡∂ 2).boundary S₀ →
        (endFrame (e 0) x).proj ∈ V.states k := by
      intro x
      by_cases hx : (endFrame (e 0) x).proj.1 ∈ (𝓡∂ 2).boundary S₀
      · obtain ⟨k, hk, -⟩ := hn x hx
        exact ⟨k, fun _ => hk⟩
      · obtain ⟨k⟩ := FramedWeb.nonempty_fin_of_end (hce 0 ⟨le_rfl, zero_le_one⟩) (x := x) hx
        exact ⟨k, fun h => absurd h hx⟩
    choose k hk using hdef
    refine ⟨nC, nE, c, e, fun j b => k (j, b), hc, he, hce, hf₀ V hV, hV.2.1.trans hv.symm,
      ?_, hf₁ V' hV', hV'.2.1.trans hv'.symm, ?_⟩
    · funext l
      ext p
      constructor
      · intro hp
        obtain ⟨hpV, hpb⟩ := V.states_subset hp
        obtain ⟨x, rfl⟩ :=
          FramedWeb.exists_endFrame_eq (hce 0 ⟨le_rfl, zero_le_one⟩) (hf₀ V hV) hpV hpb
        exact ⟨hpb, x, rfl, (hn x hpb).unique (hk x hpb) hp⟩
      · rintro ⟨hpb, x, rfl, rfl⟩
        exact hk x hpb
    · funext l
      ext p
      constructor
      · intro hp
        obtain ⟨hpV, hpb⟩ := V'.states_subset hp
        obtain ⟨x, rfl⟩ :=
          FramedWeb.exists_endFrame_eq (hce 1 ⟨zero_le_one, le_rfl⟩) (hf₁ V' hV') hpV hpb
        have hx := (hbd x).1 hpb
        exact ⟨hpb, x, rfl, (hn x hx).unique (hk x hx) ((hstate x l hx).2 hp)⟩
      · rintro ⟨hpb, x, rfl, rfl⟩
        exact (hstate x _ ((hbd x).1 hpb)).1 (hk x ((hbd x).1 hpb))
  rw [← finsum_set_coe_eq_finsum_mem, ← finsum_set_coe_eq_finsum_mem,
    ← finsum_comp_equiv L, ← finsum_comp_equiv L',
    ← finsum_comp_equiv (Equiv.arrowCongr Φ (Equiv.refl (Fin n)))]
  exact finsum_congr key

end IsCutMap

end Skein
