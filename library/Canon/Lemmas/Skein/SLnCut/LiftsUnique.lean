/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SLnCut.LiftsDrawing

/-!
# The lifts of a web in one drawing of the cut surface

Continuous lifts of a framed piece whose inner times avoid `A` are unique.  Hence any lifted
drawing of a cut drawing is a web, and all lifts of the web have this drawing: they differ in the
states at the ends over `A`, given by a choice of a state for each crossing.

## Main results

* `Skein.IsCutMap.eqOn_of_tangentMap_eq`: uniqueness of lifted pieces.
* `Skein.IsCutMap.liftsEquiv_apply_eq_of_drawing`: the lifts in one drawing.
-/

open scoped Manifold ContDiff Topology
open Set Filter

universe u

noncomputable section

namespace Skein

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n nC nE : ℕ}

open scoped Classical in
/-- The states of the ends of pieces over a web `W` given by the states `s` and a choice `σ` of a
state for each crossing. -/
def liftStates (A : Set S) (W : FramedWeb (𝓡∂ 2) S n)
    (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (s : Fin nE → Bool → Fin n) (σ : W.crossings A → Fin n) (j : Fin nE) (b : Bool) : Fin n :=
  if h : (endFrame e (j, b)).proj ∈ W.crossings A then σ ⟨_, h⟩ else s j b

namespace IsCutMap

variable {pr : S₀ → S} {A : Set S}

omit [IsManifold (𝓡∂ 2) ∞ S₀] [IsManifold (𝓡∂ 2) ∞ S] in
/-- A tangent vector of the thickened cut surface is given by its point and its image. -/
theorem eq_of_tangentMap_eq (hj : IsCutMap pr A)
    {x y : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ)} (h : x.proj = y.proj)
    (h' : tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map pr (id : ℝ → ℝ)) x =
      tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map pr (id : ℝ → ℝ)) y) :
    x = y := by
  obtain ⟨p, v⟩ := x
  obtain ⟨q, w⟩ := y
  obtain rfl : p = q := h
  exact tangentBundle_ext rfl ((hj.bijective_mfderiv_prodMap p).1
    (congrArg (fun z : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
      (z.2 : EuclideanSpace ℝ (Fin 2) × ℝ)) h'))

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A continuous lift of a framed piece with inner times off `A` is determined by the piece. -/
theorem eqOn_of_tangentMap_eq [T2Space S₀] (hj : IsCutMap pr A)
    {F G : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ)} (hF : ContinuousOn F (Icc 0 1))
    (hG : ContinuousOn G (Icc 0 1))
    (h : ∀ t ∈ Icc (0 : ℝ) 1,
      tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map pr (id : ℝ → ℝ)) (F t) =
      tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map pr (id : ℝ → ℝ)) (G t))
    (hoff : ∀ t ∈ Ioo (0 : ℝ) 1, pr (F t).proj.1 ∉ A) : EqOn F G (Icc 0 1) := by
  have hp : ∀ t ∈ Icc (0 : ℝ) 1, Prod.map pr id (F t).proj = Prod.map pr id (G t).proj :=
    fun t ht => congrArg Bundle.TotalSpace.proj (h t ht)
  have hproj : EqOn (fun t => (F t).proj) (fun t => (G t).proj) (Icc 0 1) := by
    refine EqOn.of_subset_closure (s := Ioo (0 : ℝ) 1) (fun t ht => ?_)
      ((FiberBundle.continuous_proj _ _).comp_continuousOn hF)
      ((FiberBundle.continuous_proj _ _).comp_continuousOn hG) Ioo_subset_Icc_self
      (by rw [closure_Ioo zero_ne_one])
    exact Prod.ext (hj.eq_of_notMem_wall (congrArg Prod.fst (hp t (Ioo_subset_Icc_self ht)))
      (hoff t ht)) (congrArg (fun z : S × ℝ => z.2) (hp t (Ioo_subset_Icc_self ht)) :)
  exact fun t ht => hj.eq_of_tangentMap_eq (hproj ht) (h t ht)

variable {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {c₀ : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ)}
  {e₀ : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ)}

/-- A cut drawing has a lifted drawing, carried to it by the differential of the cut map. -/
theorem exists_liftedDrawing [T2Space S₀] (hj : IsCutMap pr A) (hD : IsCutDrawing A n c e) :
    ∃ (c₀ : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ))
      (e₀ : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ)),
      IsWebParam n c₀ e₀ ∧
      webFrames c₀ e₀ = tangentPairMap (Prod.map pr (id : ℝ → ℝ)) ⁻¹' webFrames c e ∧
      webVertices e₀ = Prod.map pr id ⁻¹' {p ∈ webVertices e | p.1 ∉ A} ∧
      (∀ i, Continuous (c₀ i)) ∧ (∀ j, ContinuousOn (e₀ j) (Icc 0 1)) ∧
      (∀ i t, tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (Prod.map pr (id : ℝ → ℝ)) (c₀ i t) = c i t) ∧
      ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (Prod.map pr (id : ℝ → ℝ)) (e₀ j t) = e j t := by
  have hsnd : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × ℝ => p.2) := contDiff_snd.contMDiff
  obtain ⟨C, D, hC, hE, hex, h⟩ := hj.exists_lift_of_isCutDrawing (n := n) (c := fun _ => c)
    (e := fun _ => e)
    (fun i => ⟨(contMDiffOn_univ.1 (hD.circle i).1.1).comp hsnd,
      (continuousOn_univ.1 (hD.circle i).1.2.1).comp continuous_snd⟩)
    (fun j => ⟨(hD.edge j).1.1.comp hsnd.contMDiffOn (fun p hp => hp.2),
      (hD.edge j).1.2.1.comp continuous_snd.continuousOn (fun p hp => hp.2)⟩) (fun _ => hD)
  obtain ⟨hp, hf, hv, -⟩ := h 0
  exact ⟨C 0, D 0, hp, hf, hv, fun i => (hC i).2.comp (Continuous.prodMk_right 0),
    fun j => (hE j).2.comp (Continuous.prodMk_right 0).continuousOn fun t ht => ⟨mem_univ _, ht⟩,
    (hex 0).1, (hex 0).2⟩

/-- **The lifts in one drawing.**  Let continuous circles and edges of the cut surface be carried
to a cut drawing of `W`.  They form a web, and the lifts of `W` are this drawing with the states
of `s` away from `A` and one state for each crossing at the two ends over it. -/
theorem liftsEquiv_apply_eq_of_drawing [T2Space S₀] (hj : IsCutMap pr A)
    (hD : IsCutDrawing A n c e) {W : FramedWeb (𝓡∂ 2) S n} {s : Fin nE → Bool → Fin n}
    (hf : W.frames = webFrames c e) (hv : W.vertices = {p ∈ webVertices e | p.1 ∉ A})
    (hs : ∀ x k, (endFrame e x).proj.1 ∈ (𝓡∂ 2).boundary S →
      ((endFrame e x).proj ∈ W.states k ↔ s x.1 x.2 = k))
    (he₀ : ∀ j, ContinuousOn (e₀ j) (Icc 0 1))
    (hc : ∀ i t, tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map pr (id : ℝ → ℝ)) (c₀ i t) = c i t)
    (he : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map pr (id : ℝ → ℝ)) (e₀ j t) = e j t)
    (L : (W.crossings A → Fin n) ≃ W.lifts pr)
    (hL : ∀ σ k (p : S₀ × ℝ), pr p.1 ∈ A →
      (p ∈ (L σ).1.states k ↔ ∃ h : Prod.map pr id p ∈ W.crossings A, σ ⟨_, h⟩ = k))
    (σ : W.crossings A → Fin n) :
    (L σ).1.frames = webFrames c₀ e₀ ∧ (L σ).1.vertices = webVertices e₀ ∧
      (L σ).1.states = webStates e₀ (liftStates A W e s σ) := by
  obtain ⟨c₁, e₁, hp, hf₁, hv₁, hcc, hec, hc₁, he₁⟩ := hj.exists_liftedDrawing hD
  -- the given drawing is the lifted one
  have hcc₀ : c₀ = c₁ := by
    funext i t
    have h1 := (hc i t).trans (hc₁ i t).symm
    have h2 : (c₀ i t).proj = (c₁ i t).proj := by
      have h3 : Prod.map pr id (c₀ i t).proj = Prod.map pr id (c₁ i t).proj :=
        congrArg Bundle.TotalSpace.proj h1
      refine Prod.ext (hj.eq_of_notMem_wall (congrArg Prod.fst h3) ?_)
        (congrArg (fun z : S × ℝ => z.2) h3 :)
      rw [show pr (c₀ i t).proj.1 = (c i t).proj.1 from
        congrArg (fun z : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) => z.proj.1) (hc i t)]
      exact ((hD.circle i).2.2 t).2
    exact hj.eq_of_tangentMap_eq h2 h1
  have hee : ∀ j, EqOn (e₀ j) (e₁ j) (Icc 0 1) := fun j =>
    hj.eqOn_of_tangentMap_eq (he₀ j) (hec j) (fun t ht => (he j t ht).trans (he₁ j t ht).symm)
      fun t ht => by
        rw [show pr (e₀ j t).proj.1 = (e j t).proj.1 from congrArg
          (fun z : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) => z.proj.1)
            (he j t (Ioo_subset_Icc_self ht))]
        exact ((hD.edge j).2 t ht).2
  have hend : ∀ x, endFrame e₀ x = endFrame e₁ x := fun x => hee x.1 (endTime_mem_Icc x.2)
  have hfr : webFrames c₀ e₀ = webFrames c₁ e₁ := by
    rw [hcc₀, webFrames, webFrames]
    refine congrArg _ (iUnion_congr fun j => framedPoints_eq_of_framing (a := fun _ => 0)
      (b := fun _ => 1) (fun _ _ => one_pos) (fun r hr => by rw [hee j hr]) fun r hr => ?_)
    rw [hee j hr]
    simp only [one_smul, zero_smul, add_zero]
    rfl
  have hvx : webVertices e₀ = webVertices e₁ := by
    simp only [webVertices, hend]
  have hst : ∀ s' : Fin nE → Bool → Fin n, webStates e₀ s' = webStates e₁ s' := fun s' => by
    funext k
    simp only [webStates, hend]
  have hπ : ∀ x, Prod.map pr id (endFrame e₁ x).proj = (endFrame e x).proj := fun x =>
    congrArg Bundle.TotalSpace.proj (he₁ x.1 _ (endTime_mem_Icc x.2))
  obtain ⟨hlf, hlv, hlb, -⟩ := (L σ).2
  have h1 : (L σ).1.frames = webFrames c₁ e₁ := by rw [hlf, hf₁, hf]
  refine ⟨h1.trans hfr.symm, by rw [hvx, hlv, hv₁, hv], ?_⟩
  rw [hst]
  funext k
  ext p
  -- the state at an end
  have hval : ∀ x, liftStates A W e s σ x.1 x.2 = k ↔
      (∃ h : (endFrame e x).proj ∈ W.crossings A, σ ⟨_, h⟩ = k) ∨
        ((endFrame e x).proj ∉ W.crossings A ∧ s x.1 x.2 = k) := fun x => by
    unfold liftStates
    split_ifs with h
    · exact ⟨fun hk => .inl ⟨h, hk⟩, fun hk => hk.elim (fun ⟨_, hk⟩ => hk) fun hk => absurd h hk.1⟩
    · exact ⟨fun hk => .inr ⟨h, hk⟩, fun hk => hk.elim (fun ⟨h', _⟩ => absurd h' h) And.right⟩
  have hdis := Set.disjoint_left.1 hj.disjoint_wall_boundary
  have hcr : ∀ x, (endFrame e x).proj.1 ∈ A → (endFrame e x).proj ∈ W.crossings A := fun x hx =>
    ⟨FramedWeb.endFrame_mem_carrier hf x, hx⟩
  constructor
  · intro hk
    obtain ⟨hpV, hb⟩ := FramedWeb.states_subset _ hk
    obtain ⟨x, rfl⟩ := FramedWeb.exists_endFrame_eq hp h1 hpV hb
    refine ⟨hb, x, rfl, (hval x).2 ?_⟩
    rcases (hj.mem_boundary_iff _).1 hb with hbS | hA'
    · have h2 := (hlb k _ hbS).1 hk
      rw [hπ] at h2
      have h3 : (endFrame e x).proj.1 ∈ (𝓡∂ 2).boundary S := by
        rw [← hπ]; exact hbS
      exact .inr ⟨fun hc => hdis hc.2 h3, (hs x k h3).1 h2⟩
    · obtain ⟨hc, hk'⟩ := (hL σ k _ hA').1 hk
      refine .inl ⟨(hπ x) ▸ hc, ?_⟩
      rw [← hk']
      exact congrArg σ (Subtype.ext (hπ x).symm)
  · rintro ⟨hb, x, rfl, hk⟩
    rcases (hj.mem_boundary_iff _).1 hb with hbS | hA'
    · have h3 : (endFrame e x).proj.1 ∈ (𝓡∂ 2).boundary S := by
        rw [← hπ]; exact hbS
      refine (hlb k _ hbS).2 ?_
      rw [hπ]
      rcases (hval x).1 hk with ⟨hc, -⟩ | ⟨-, hk'⟩
      · exact absurd h3 (hdis hc.2)
      · exact (hs x k h3).2 hk'
    · have h3 : (endFrame e x).proj.1 ∈ A := by
        rw [← hπ]; exact hA'
      rcases (hval x).1 hk with ⟨hc, hk'⟩ | ⟨hc, -⟩
      · refine (hL σ k _ hA').2 ⟨(hπ x).symm ▸ hc, ?_⟩
        rw [← hk']
        exact congrArg σ (Subtype.ext (hπ x))
      · exact absurd (hcr x h3) hc

end IsCutMap

end Skein
