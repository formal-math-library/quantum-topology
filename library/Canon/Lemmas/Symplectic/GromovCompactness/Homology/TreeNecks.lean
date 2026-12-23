/-
The nested neighbourhoods of the nodes of a bubble tree in the parameter disc.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Homology.Reparametrise
import Canon.Lemmas.Symplectic.GromovCompactness.Tree.Data
import Mathlib.Topology.Separation.Regular

/-!
# The necks of a bubble tree

Fix changes of parameters `g v` for the vertices of rooted data such that for each edge the
complement of a small ball about the upper node is carried into the small ball about the lower
one.  The images of these sets in the disc are then nested as the tree is: they give a closed and
an open set for each edge, between which lies its neck, and two necks never meet.

## Main definition

* `Symplectic.GromovCompactness.RootedData.IsSeparated D g ε`: the conditions on `g` and `ε`.

## Main results

* `IsSeparated.smul_mem_openDisc`: the sphere components go into the open disc.
* `IsSeparated.exists_nested`: the nested sets.
-/

open Filter Topology Set Metric OnePoint JHolomorphic

noncomputable section

universe u

namespace Symplectic.GromovCompactness

/-- The open unit disc in the sphere is kept by an automorphism of the closed disc. -/
theorem smul_mem_openDisc {g : GL (Fin 2) ℂ} (hg : IsDiscAutomorphism g) {x : OnePoint ℂ}
    (hx : x ∈ OnePoint.some '' ball (0 : ℂ) 1) : g • x ∈ OnePoint.some '' ball (0 : ℂ) 1 := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, hb'⟩ :=
    (isDiscAutomorphism_iff.1 hg (a : OnePoint ℂ)).2 (coe_mem_closedDisc.2 (mem_ball_zero_iff.1 ha).le)
  refine ⟨b, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hb).lt_of_ne fun hb1 => ?_), hb'⟩
  obtain ⟨θ, β, hβ, h⟩ := exists_eqOn_discMobius (isDiscAutomorphism_inv hg)
  have h1 := norm_discMobius_eq_one (θ := θ) hβ hb1
  rw [← h hb] at h1
  simp only [hb'] at h1
  simp only [inv_smul_smul, OnePoint.elim_some, id] at h1
  exact (mem_ball_zero_iff.1 ha).ne h1

/-- A node is in its balls. -/
theorem mem_nodeBall_self (x : OnePoint ℂ) {ε : ℝ} (hε : 0 < ε) : x ∈ nodeBall x ε :=
  mem_of_mem_nhds (nodeBall_mem_nhds x hε)

/-- Balls about a node grow with the radius. -/
theorem nodeBall_mono (x : OnePoint ℂ) {ε ε' : ℝ} (h : 0 < ε) (hle : ε ≤ ε') :
    nodeBall x ε ⊆ nodeBall x ε' := by
  induction x using OnePoint.rec with
  | infty =>
    exact insert_subset_insert (image_mono fun z hz => (inv_anti₀ h hle).trans_lt hz)
  | coe z => exact image_mono (ball_subset_ball hle)

/-- Below a vertex other than it one is below one of its children. -/
theorem IsBelow.exists_child {V : Type*} {parent : V → V} {root a b : V}
    (h : IsBelow parent root a b) (hne : b ≠ a) :
    ∃ c, c ≠ root ∧ parent c = a ∧ IsBelow parent root c b := by
  obtain h | ⟨c, hbc, hca⟩ := Relation.ReflTransGen.cases_tail h
  · exact absurd h.symm hne
  · exact ⟨c, hca.1, hca.2, hbc⟩

namespace RootedData

variable {M : Type u} (D : RootedData M)

/-- The points of the plane that the change of the parent carries from near the lower node. -/
def downSet (g : D.vertex → GL (Fin 2) ℂ) (ε : ℝ) (c : D.vertex) : Set ℂ :=
  {z | (g (D.parent c))⁻¹ • (z : OnePoint ℂ) ∈ nodeBall (D.down c) ε}

/-- The points of the plane that the change of `c` carries from away from the upper node. -/
def upCompl (g : D.vertex → GL (Fin 2) ℂ) (ε : ℝ) (c : D.vertex) : Set ℂ :=
  {z | (g c)⁻¹ • (z : OnePoint ℂ) ∉ nodeBall (D.up c) ε}

/-- The changes of parameters `g` collapse each component into the small ball at its node on the
parent, and the small balls about the nodes of a component are disjoint. -/
structure IsSeparated (g : D.vertex → GL (Fin 2) ℂ) (ε : ℝ) : Prop where
  /-- Discs are reparametrised by automorphisms. -/
  isAut : ∀ v, D.isDisc v → IsDiscAutomorphism (g v)
  /-- Away from the upper node a component goes near the lower one. -/
  collapse : ∀ c, c ≠ D.root → ∀ x, x ∉ nodeBall (D.up c) ε →
    ((g (D.parent c))⁻¹ * g c) • x ∈ nodeBall (D.down c) ε
  /-- The balls towards a child and towards the parent are disjoint. -/
  down_up : ∀ c, c ≠ D.root → D.parent c ≠ D.root →
    Disjoint (nodeBall (D.down c) ε) (nodeBall (D.up (D.parent c)) ε)
  /-- The balls towards two children are disjoint. -/
  down_down : ∀ a c, a ≠ D.root → c ≠ D.root → a ≠ c → D.parent a = D.parent c →
    Disjoint (nodeBall (D.down a) ε) (nodeBall (D.down c) ε)
  /-- On a disc the ball towards a sphere is inside. -/
  interior : ∀ c, c ≠ D.root → ¬D.isDisc c → D.isDisc (D.parent c) →
    nodeBall (D.down c) ε ⊆ OnePoint.some '' ball (0 : ℂ) 1

variable {D} {g : D.vertex → GL (Fin 2) ℂ} {ε : ℝ}

/-- Near the lower node of a sphere the changes lead into the open disc. -/
theorem IsSeparated.mem_openDisc (h : D.IsSeparated g ε) {c : D.vertex} (hc : ¬D.isDisc c)
    {y : OnePoint ℂ} (hy : (g (D.parent c))⁻¹ • y ∈ nodeBall (D.down c) ε) :
    y ∈ OnePoint.some '' ball (0 : ℂ) 1 := by
  induction hk : D.rank c using Nat.strong_induction_on generalizing c with
  | _ k ih =>
    have hcr : c ≠ D.root := fun e => hc (e ▸ D.isDisc_root)
    by_cases hp : D.isDisc (D.parent c)
    · simpa using smul_mem_openDisc (h.isAut _ hp) (h.interior c hcr hc hp hy)
    · have hpr : D.parent c ≠ D.root := fun e => hp (e ▸ D.isDisc_root)
      refine ih _ (hk ▸ D.isRootedBy c hcr) hp ?_ rfl
      have := h.collapse _ hpr _ (disjoint_left.1 (h.down_up c hcr hpr) hy)
      rwa [mul_smul, smul_inv_smul] at this

/-- Away from the upper node a sphere component goes into the open disc. -/
theorem IsSeparated.smul_mem_openDisc (h : D.IsSeparated g ε) {c : D.vertex} (hc : ¬D.isDisc c)
    {x : OnePoint ℂ} (hx : x ∉ nodeBall (D.up c) ε) :
    g c • x ∈ OnePoint.some '' ball (0 : ℂ) 1 := by
  refine h.mem_openDisc hc ?_
  rw [← mul_smul]
  exact h.collapse c (fun e => hc (e ▸ D.isDisc_root)) x hx

/-- A sphere's set misses the circle. -/
theorem IsSeparated.norm_lt_one (h : D.IsSeparated g ε) {c : D.vertex} (hc : ¬D.isDisc c) {z : ℂ}
    (hz : z ∈ D.downSet g ε c) : ‖z‖ < 1 := by
  obtain ⟨a, ha, he⟩ := h.mem_openDisc hc hz
  rwa [OnePoint.coe_injective he, mem_ball_zero_iff] at ha

/-- The set of the component is in the set of its node on the parent. -/
theorem IsSeparated.upCompl_subset (h : D.IsSeparated g ε) {c : D.vertex} (hc : c ≠ D.root) :
    D.upCompl g ε c ⊆ D.downSet g ε c := fun z hz => by
  have := h.collapse c hc _ hz
  rwa [mul_smul, smul_inv_smul] at this

/-- The set of a node is in the set of the component that carries it. -/
theorem IsSeparated.downSet_subset (h : D.IsSeparated g ε) {c : D.vertex} (hc : c ≠ D.root)
    (hp : D.parent c ≠ D.root) : D.downSet g ε c ⊆ D.upCompl g ε (D.parent c) :=
  fun _ hz => disjoint_left.1 (h.down_up c hc hp) hz

/-- Two children of one component have disjoint sets. -/
theorem IsSeparated.disjoint_downSet (h : D.IsSeparated g ε) {a c : D.vertex} (ha : a ≠ D.root)
    (hc : c ≠ D.root) (hne : a ≠ c) (hp : D.parent a = D.parent c) :
    Disjoint (D.downSet g ε a) (D.downSet g ε c) :=
  disjoint_left.2 fun z hza hzc => disjoint_left.1 (h.down_down a c ha hc hne hp) hza
    (by simpa [downSet, hp] using hzc)

/-- The sets of the ancestors contain those of the branch. -/
theorem IsSeparated.mem_downSet_of_isBelow (h : D.IsSeparated g ε) {a c : D.vertex}
    (ha : a ≠ D.root) (hb : IsBelow D.parent D.root a c) {z : ℂ} (hz : z ∈ D.downSet g ε c) :
    z ∈ D.downSet g ε a := by
  induction hb using Relation.ReflTransGen.head_induction_on with
  | refl => exact hz
  | @head x y hxy hya ih =>
    have hy : y ≠ D.root := fun e => not_isBelow_root ha (e ▸ hya)
    exact ih (h.upCompl_subset hy (hxy.2 ▸ h.downSet_subset hxy.1 (hxy.2 ▸ hy) hz))

/-- The sets that contain one point form a chain in the tree. -/
theorem IsSeparated.isBelow_or (h : D.IsSeparated g ε) {a c : D.vertex} (ha : a ≠ D.root)
    (hc : c ≠ D.root) {z : ℂ} (hza : z ∈ D.downSet g ε a) (hzc : z ∈ D.downSet g ε c) :
    IsBelow D.parent D.root a c ∨ IsBelow D.parent D.root c a := by
  induction hk : D.rank a using Nat.strong_induction_on generalizing a with
  | _ k ih =>
    have hab : IsBelow D.parent D.root (D.parent a) c ∧ c ≠ D.parent a ∨
        IsBelow D.parent D.root c (D.parent a) := by
      rcases eq_or_ne (D.parent a) D.root with he | hne
      · exact Or.inl ⟨he ▸ D.isRootedBy.isBelow_root c, he ▸ hc⟩
      · rcases ih _ (hk ▸ D.isRootedBy a ha) hne
          (h.upCompl_subset hne (h.downSet_subset ha hne hza)) rfl with hb | hb
        · rcases eq_or_ne c (D.parent a) with he | hne'
          · exact Or.inr (he ▸ isBelow_refl _)
          · exact Or.inl ⟨hb, hne'⟩
        · exact Or.inr hb
    rcases hab with ⟨hb, hne⟩ | hb
    · obtain ⟨d, hd, hda, hdc⟩ := hb.exists_child hne
      rcases eq_or_ne a d with rfl | had
      · exact Or.inl hdc
      · exact absurd (h.mem_downSet_of_isBelow hd hdc hzc)
          (disjoint_left.1 (h.disjoint_downSet ha hd had hda.symm) hza)
    · exact Or.inr (.of_parent ha hb)

/-- Two necks do not meet. -/
theorem IsSeparated.disjoint_neck (h : D.IsSeparated g ε) {a c : D.vertex} (ha : a ≠ D.root)
    (hc : c ≠ D.root) (hne : a ≠ c) {z : ℂ} (hza : z ∈ D.downSet g ε a)
    (hza' : z ∉ D.upCompl g ε a) (hzc : z ∈ D.downSet g ε c) : z ∈ D.upCompl g ε c := by
  rcases h.isBelow_or ha hc hza hzc with hb | hb
  · obtain ⟨d, hd, rfl, hdc⟩ := hb.exists_child hne.symm
    exact absurd (h.downSet_subset hd ha (h.mem_downSet_of_isBelow hd hdc hzc)) hza'
  · obtain ⟨d, hd, rfl, hda⟩ := hb.exists_child hne
    exact h.downSet_subset hd hc (h.mem_downSet_of_isBelow hd hda hza)

/-- A point in the set of a component and outside those of its children is in no neck. -/
theorem IsSeparated.mem_upCompl_of_mem_downSet (h : D.IsSeparated g ε) {v e : D.vertex}
    (he : e ≠ D.root) {z : ℂ} (hv : v = D.root ∨ z ∈ D.upCompl g ε v)
    (hch : ∀ c, c ≠ D.root → D.parent c = v → z ∉ D.downSet g ε c)
    (hz : z ∈ D.downSet g ε e) : z ∈ D.upCompl g ε e := by
  have hnot : ¬(IsBelow D.parent D.root v e ∧ e ≠ v) := fun ⟨hb, hne⟩ => by
    obtain ⟨c, hc, hcv, hce⟩ := hb.exists_child hne
    exact hch c hc hcv (h.mem_downSet_of_isBelow hc hce hz)
  rcases hv with rfl | hzv
  · exact absurd ⟨D.isRootedBy.isBelow_root e, he⟩ hnot
  rcases eq_or_ne e v with rfl | hne
  · exact hzv
  by_cases hvr : v = D.root
  · exact absurd ⟨hvr ▸ D.isRootedBy.isBelow_root e, hne⟩ hnot
  rcases h.isBelow_or hvr he (h.upCompl_subset hvr hzv) hz with hb | hb
  · exact absurd ⟨hb, hne⟩ hnot
  · obtain ⟨d, hd, rfl, hdv⟩ := hb.exists_child hne.symm
    exact h.downSet_subset hd he (h.mem_downSet_of_isBelow hd hdv (h.upCompl_subset hvr hzv))

/-- **The nested sets.**  For each edge a closed and an open set between the two sets of the edge
and a closed part of the neck between them. -/
theorem IsSeparated.exists_nested (h : D.IsSeparated g ε) :
    ∃ K N F : D.vertex → Set ℂ, (∀ c, IsClosed (K c)) ∧ (∀ c, IsOpen (N c)) ∧
      (∀ c, IsClosed (F c)) ∧ ∀ c, c ≠ D.root → D.upCompl g ε c ⊆ K c ∧ K c ⊆ N c ∧
        N c ⊆ D.downSet g ε c ∧ F c ⊆ D.downSet g ε c \ D.upCompl g ε c ∧ N c \ K c ⊆ F c := by
  have key : ∀ c, ∃ K N F : Set ℂ, IsClosed K ∧ IsOpen N ∧ IsClosed F ∧
      (c ≠ D.root → D.upCompl g ε c ⊆ K ∧ K ⊆ N ∧ N ⊆ D.downSet g ε c ∧
        F ⊆ D.downSet g ε c \ D.upCompl g ε c ∧ N \ K ⊆ F) := by
    intro c
    rcases eq_or_ne c D.root with hc | hc
    · exact ⟨∅, ∅, ∅, isClosed_empty, isOpen_empty, isClosed_empty, fun h => absurd hc h⟩
    have hcont : ∀ A : GL (Fin 2) ℂ, Continuous fun z : ℂ => A • (z : OnePoint ℂ) := fun A =>
      (continuous_gl_smul A).comp continuous_coe
    have hC : IsClosed (D.upCompl g ε c) :=
      ((isOpen_nodeBall _ ε).preimage (hcont _)).isClosed_compl
    obtain ⟨O₂, hO₂, hC₂, hB⟩ := normal_exists_closure_subset hC
      ((isOpen_nodeBall _ ε).preimage (hcont _)) (h.upCompl_subset hc)
    obtain ⟨O₁, hO₁, hC₁, h12⟩ := normal_exists_closure_subset hC hO₂ hC₂
    exact ⟨closure O₁, O₂, closure O₂ \ O₁, isClosed_closure, hO₂, isClosed_closure.sdiff hO₁,
      fun _ => ⟨hC₁.trans subset_closure, h12, subset_closure.trans hB,
        fun z hz => ⟨hB hz.1, fun hz' => hz.2 (hC₁ hz')⟩,
        fun z hz => ⟨subset_closure hz.1, fun hz' => hz.2 (subset_closure hz')⟩⟩⟩
  choose K N F hK hN hF hp using key
  exact ⟨K, N, F, hK, hN, hF, hp⟩

end RootedData

end Symplectic.GromovCompactness
