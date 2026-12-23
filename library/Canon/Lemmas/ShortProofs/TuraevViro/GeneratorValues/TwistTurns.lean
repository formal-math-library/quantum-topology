/-
The bands of a twist on a decomposition that reduces to its paths.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Dimension
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BraidReduction
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CutRegions
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ReduceBand
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SpineTransport
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.StateNets
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TwistSteps

/-!
# The bands of a twist

Let the circles, a straight and a wound arc be four subdivided paths covering a spine of a sphere,
with the orders of the twist among the spine darts.  Forward moves leave these paths alone, so the
functionals of two bands of one shape along either arc differ on the image of the cylinder
operator by the twist of the colour of a disc.

## Main definitions

* `IsTwistTurns`: the four paths on a spine.

## Main results

* `IsTwistTurns.exists_isTwistSteps`: the paths after forward moves.
* `Reduction.exists_spineMap`: maps of spines after forward moves.
* `IsTwistTurns.bandFunctional_eq_mul`: the two functionals.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open TuraevViro.Excision (leftDualColours)

/-- Four paths with the orders of `IsTwistSteps` among the darts of the spine `Γ`, all of whose
darts are steps or reversed steps. -/
structure IsTwistTurns {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (Γ : Set E)
    {N : ℕ} (p : Fin 4 → Fin (N + 1) → D) : Prop where
  injective : Function.Injective fun x : Fin 4 × Fin (N + 1) × Bool =>
    cond x.2.2 (p x.1 x.2.1) (M.flip (p x.1 x.2.1))
  edge_mem : ∀ d, M.edge d ∈ Γ ↔ ∃ i a, d = p i a ∨ d = M.flip (p i a)
  inner : ∀ i (a : Fin N), IsNextIn M Γ (M.flip (p i a.castSucc)) (p i a.succ) ∧
    IsNextIn M Γ (p i a.succ) (M.flip (p i a.castSucc))
  next_first : IsNextIn M Γ (p 0 0) (p 2 0) ∧ IsNextIn M Γ (p 2 0) (p 3 0) ∧
    IsNextIn M Γ (p 3 0) (M.flip (p 0 (Fin.last N))) ∧
    IsNextIn M Γ (M.flip (p 0 (Fin.last N))) (p 0 0)
  next_second : IsNextIn M Γ (p 1 0) (M.flip (p 2 (Fin.last N))) ∧
    IsNextIn M Γ (M.flip (p 2 (Fin.last N))) (M.flip (p 3 (Fin.last N))) ∧
    IsNextIn M Γ (M.flip (p 3 (Fin.last N))) (M.flip (p 1 (Fin.last N))) ∧
    IsNextIn M Γ (M.flip (p 1 (Fin.last N))) (p 1 0)

attribute [local instance] Reduction.finite

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {A : Set F} {Γ : Set E} {N : ℕ} {p : Fin 4 → Fin (N + 1) → D}

/-- **The paths after forward moves.** -/
theorem IsTwistTurns.exists_isTwistSteps (h : IsTwistTurns M Γ p) (X : Reduction M A Γ)
    (hX : ∀ y, y ∈ Set.range X.dartBelow ↔ M.edge y ∈ Γ) :
    ∃ p' : Fin 4 → Fin (N + 1) → X.Dart,
      (∀ i a, X.dartBelow (p' i a) = p i a) ∧ IsTwistSteps X.map p' := by
  choose p' hp' using fun i a => (hX (p i a)).2 ((h.edge_mem _).2 ⟨i, a, Or.inl rfl⟩)
  have hf : ∀ i a, X.dartBelow (X.map.flip (p' i a)) = M.flip (p i a) := fun i a => by
    rw [X.flip_apply, hp']
  have hr : ∀ {x y : X.Dart} {d d' : D}, X.dartBelow x = d → X.dartBelow y = d' →
      IsNextIn M Γ d d' → X.map.rot x = y := by
    rintro x y d d' rfl rfl ⟨n, hn, hm⟩
    exact X.rot_eq_of_turn hX hn hm
  obtain ⟨a₁, a₂, a₃, a₄⟩ := h.next_first
  obtain ⟨b₁, b₂, b₃, b₄⟩ := h.next_second
  refine ⟨p', hp', ⟨⟨⟨fun x y e => h.injective ?_, fun z => ?_⟩, fun i a =>
      ⟨hr (hf _ _) (hp' _ _) (h.inner i a).1, hr (hp' _ _) (hf _ _) (h.inner i a).2⟩⟩,
    ⟨hr (hp' _ _) (hp' _ _) a₁, hr (hp' _ _) (hp' _ _) a₂, hr (hp' _ _) (hf _ _) a₃,
      hr (hf _ _) (hp' _ _) a₄⟩,
    ⟨hr (hp' _ _) (hf _ _) b₁, hr (hf _ _) (hf _ _) b₂, hr (hf _ _) (hf _ _) b₃,
      hr (hf _ _) (hp' _ _) b₄⟩⟩⟩
  · have e' := congrArg X.dartBelow e
    obtain ⟨i, a, s⟩ := x
    obtain ⟨j, b, s'⟩ := y
    cases s <;> cases s' <;> simpa only [cond_true, cond_false, hp', hf] using e'
  · obtain ⟨i, a, e | e⟩ := (h.edge_mem _).1 ((hX _).1 ⟨z, rfl⟩)
    · exact ⟨(i, a, true), X.reduces.injective ((hp' i a).trans e.symm)⟩
    · exact ⟨(i, a, false), X.reduces.injective ((hf i a).trans e.symm)⟩

/-- **Maps of spines after forward moves.**  When the darts that are left are those over the
spine, a map between two spines inside it gives one between the spines above them. -/
theorem Reduction.exists_spineMap (X : Reduction M A Γ)
    (hX : ∀ y, y ∈ Set.range X.dartBelow ↔ M.edge y ∈ Γ) {Γ₀ Γ₁ : Set E} (h₀ : Γ₀ ⊆ Γ)
    (h₁ : Γ₁ ⊆ Γ) {g : D → D} (hg : IsSpineMap M A Γ₀ M A Γ₁ g) {Γ₀' Γ₁' : Set X.Edge}
    (hm₀ : ∀ x, X.map.edge x ∈ Γ₀' ↔ M.edge (X.dartBelow x) ∈ Γ₀)
    (hm₁ : ∀ x, X.map.edge x ∈ Γ₁' ↔ M.edge (X.dartBelow x) ∈ Γ₁) :
    ∃ g' : X.Dart → X.Dart,
      (∀ x, X.map.edge x ∈ Γ₀' → X.dartBelow (g' x) = g (X.dartBelow x)) ∧
        IsSpineMap X.map X.cells Γ₀' X.map X.cells Γ₁' g' := by
  classical
  have hex : ∀ x, ∃ y, X.map.edge x ∈ Γ₀' → X.dartBelow y = g (X.dartBelow x) := fun x => by
    by_cases hx : X.map.edge x ∈ Γ₀'
    · obtain ⟨y, hy⟩ := (hX _).2 (h₁ (hg.edge_mem _ ((hm₀ x).1 hx)))
      exact ⟨y, fun _ => hy⟩
    · exact ⟨x, fun h => absurd h hx⟩
  choose g' hg' using hex
  have hedge : ∀ x, X.map.edge x ∈ Γ₀' → X.map.edge (g' x) ∈ Γ₁' := fun x hx => by
    rw [hm₁, hg' x hx]
    exact hg.edge_mem _ ((hm₀ x).1 hx)
  have hcell : ∀ x, X.map.face x ∈ X.cells ↔ M.face (X.dartBelow x) ∈ A := fun x => by
    rw [← X.reduces.face_apply, X.reduces.mem_cells]
  -- a first turn above is a first turn below
  have hdown : ∀ {Δ : Set E} {Δ' : Set X.Edge},
      (∀ x, X.map.edge x ∈ Δ' ↔ M.edge (X.dartBelow x) ∈ Δ) → Δ ⊆ Γ → ∀ x n,
      (∀ m < n, X.map.edge (X.map.rot^[m + 1] x) ∉ Δ') →
      ∃ n', X.dartBelow (X.map.rot^[n + 1] x) = M.rot^[n' + 1] (X.dartBelow x) ∧
        ∀ m < n', M.edge (M.rot^[m + 1] (X.dartBelow x)) ∉ Δ := by
    intro Δ Δ' hΔ hsub x n hmin
    obtain ⟨n', hn', hm'⟩ := firstReturn_comp X.reduces.rot_first_return X.reduces.injective
      (j := (Subtype.val : {y // X.map.edge y ∈ Δ'} → X.Dart)) n x
      fun m hm ⟨⟨y, hy⟩, e⟩ => hmin m hm (e ▸ hy)
    refine ⟨n', hn', fun m hm he => hm' m hm ?_⟩
    obtain ⟨y, hy⟩ := (hX _).2 (hsub he)
    exact ⟨⟨y, (hΔ y).2 (hy ▸ he)⟩, hy⟩
  refine ⟨g', hg', ⟨hedge, fun x y hx hy e => ?_, fun y hy => ?_, fun x hx => ?_, fun x hx => ?_,
    fun x n hx hn hmin => ?_⟩⟩
  · refine X.reduces.injective (hg.injOn _ _ ((hm₀ x).1 hx) ((hm₀ y).1 hy) ?_)
    rw [← hg' x hx, ← hg' y hy, e]
  · obtain ⟨d, hd, e⟩ := hg.surj _ ((hm₁ y).1 hy)
    obtain ⟨x, rfl⟩ := (hX d).2 (h₀ hd)
    exact ⟨x, (hm₀ x).2 hd, X.reduces.injective ((hg' x ((hm₀ x).2 hd)).trans e)⟩
  · refine X.reduces.injective ?_
    rw [hg' _ (by rwa [X.map.edge_flip_eq]), X.flip_apply, X.flip_apply, hg' x hx,
      hg.flip_eq _ ((hm₀ x).1 hx)]
  · rw [hcell, hcell, hg' x hx, hg.face_mem_iff _ ((hm₀ x).1 hx)]
  · obtain ⟨n₁, e₁, hn₁⟩ := hdown hm₀ h₀ x n hmin
    obtain ⟨n₂, e₂, hn₂⟩ := hg.turn _ n₁ ((hm₀ x).1 hx) (e₁ ▸ (hm₀ _).1 hn) hn₁
    obtain ⟨n', hn', hmin'⟩ := exists_first_turn (M := X.map) (Γ := Γ₁') (d := g' x)
      ⟨_, rfl, hedge x hx⟩
    obtain ⟨n₃, e₃, hn₃⟩ := hdown hm₁ h₁ (g' x) n' hmin'
    rw [hg' x hx] at e₃ hn₃
    have hmem₂ : M.edge (M.rot^[n₂ + 1] (g (X.dartBelow x))) ∈ Γ₁ := by
      rw [e₂, ← e₁]
      exact hg.edge_mem _ ((hm₀ _).1 hn)
    have hmem₃ : M.edge (M.rot^[n₃ + 1] (g (X.dartBelow x))) ∈ Γ₁ := by
      rw [← e₃]
      exact (hm₁ _).1 hn'
    obtain rfl : n₂ = n₃ := by
      rcases lt_trichotomy n₂ n₃ with h | h | h
      exacts [absurd hmem₂ (hn₃ _ h), h, absurd hmem₃ (hn₂ _ h)]
    refine ⟨n', X.reduces.injective ?_, hmin'⟩
    rw [e₃, e₂, ← e₁, hg' _ hn]

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {o : Orientation M} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {Y : F → Option (Center C)} {Rm ρ : Type t} [Finite Rm] [Fintype ρ]
  {S : BandShape C Rm ρ} {Γ₀ Γ₁ : Set E} {j : Rm → D} {disc : ρ → F} {g : D → D}

/-- **The two functionals differ by the twist.**  The spine of the four paths is full and joined
in a sphere, the discs begin at the two marked points and `g` carries the spine without the
wound arc, step by step, to that without the straight one. -/
theorem IsTwistTurns.bandFunctional_eq_mul (h : IsTwistTurns M Γ p)
    (hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0)
    (hθ : IsRibbon (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality))
    (r : {r : TensorCat.SimpleClass C → k //
      ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (hr : ∀ i, r.1 (TensorCat.SimpleClass.dual k i) = r.1 i)
    (hf : IsFullSpine M {f | Y f = none} Γ) (hA : ∀ d, M.edge d ∉ Γ → Y (M.face d) = none)
    (hconn : ∀ d d', M.component d = M.component d')
    (hχ : ∀ d, M.componentEulerChar (M.component d) = 2)
    (hjoin : ∀ v w, OnSpine M Γ v → OnSpine M Γ w → Relation.ReflTransGen
      (fun a b => ∃ d, M.edge d ∈ Γ ∧ M.vert d = a ∧ M.vert (M.flip d) = b) v w)
    (hbase : ∀ f, Y f ≠ none →
      M.vert (base.1 f) = M.vert (p 0 0) ∨ M.vert (base.1 f) = M.vert (p 1 0))
    (hΓ₀ : ∀ x, M.edge x ∈ Γ₀ ↔ ∃ i, i ≠ 3 ∧ ∃ a, x = p i a ∨ x = M.flip (p i a))
    (hΓ₁ : ∀ x, M.edge x ∈ Γ₁ ↔ ∃ i, i ≠ 2 ∧ ∃ a, x = p i a ∨ x = M.flip (p i a))
    (hg : IsSpineMap M {f | Y f = none} Γ₀ M {f | Y f = none} Γ₁ g)
    (hgp : ∀ a, g (p 0 a) = p 0 a ∧ g (p 1 a) = p 1 a ∧ g (p 2 a) = p 3 a)
    (h₀ : IsBandIn S M o base Y Γ₀ j disc) (hs₀ : h₀.cutRim.IsCutSphere k C o base)
    (h₁ : IsBandIn S M o base Y Γ₁ (g ∘ j) disc) (hs₁ : h₁.cutRim.IsCutSphere k C o base)
    {b₀ : Rm} (hb₀ : M.vert (g (j b₀)) ≠ M.vert (M.flip (g (j b₀))))
    {t : k} (ht : (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).inv.app
        (treeColour (leftDualColours Y (M.face (M.flip (p 1 (Fin.last N))))) ⊗
          𝟙_ (DrinfeldCenter C)) = t • 𝟙 _)
    (gr : ∀ lam q, 𝟙_ C ⟶ S.rootObj lam q) (θ : ∀ lam i, (𝟙_ C ⟶ S.discObj lam i) →ₗ[k] k)
    (w : k) {x : extendedStateSpace k C M o base Y}
    (hx : x ∈ LinearMap.range (TuraevViro.cylinderOperator k M o base Y r)) :
    h₁.bandFunctional hs₁ gr θ r.1 w x = t * h₀.bandFunctional hs₀ gr θ r.1 w x := by
  classical
  obtain ⟨ν, hrim⟩ := exists_isCutRim (A := {f | Y f = none}) hA
  have hne : Γ.Nonempty := ⟨_, (h.edge_mem (p 0 0)).2 ⟨0, 0, Or.inl rfl⟩⟩
  obtain ⟨X, -, hX, hX₃, -⟩ := hrim.exists_reduced_of_graph hf hconn hχ hne hjoin
  obtain ⟨p', hp', hP⟩ := h.exists_isTwistSteps X hX
  obtain ⟨o', base', ψ, n, hR, hψ, hA', -, hb⟩ :=
    X.reduces.exists_readsBands (k := k) (C := C) hdim o base
  have hinj : Function.Injective X.dartBelow := X.reduces.injective
  have hflip : ∀ i a, X.dartBelow (X.map.flip (p' i a)) = M.flip (p i a) := fun i a => by
    rw [X.flip_apply, hp']
  -- the ends at the two marked points
  have hend : ∀ x, M.vert (X.dartBelow x) = M.vert (p 0 0) ∨
      M.vert (X.dartBelow x) = M.vert (p 1 0) → hP.toIsPathSystem.IsEnd x := by
    intro x hx
    rw [← hp' 0 0, ← hp' 1 0, ← X.reduces.vert_eq_iff, ← X.reduces.vert_eq_iff] at hx
    obtain ⟨f₁, f₂, f₃, f₄⟩ := hP.rot_first
    obtain ⟨s₁, s₂, s₃, s₄⟩ := hP.rot_second
    rw [hP.isEnd_iff_mem]
    rcases hx with hx | hx <;>
      obtain ⟨i, hi⟩ := ((X.map.vert_eq_iff _ _).1 hx.symm).exists_nat_pow_eq
    · have key : ∀ i : ℕ, (X.map.rot ^ i) (p' 0 0) ∈
          [p' 0 0, p' 2 0, p' 3 0, X.map.flip (p' 0 (Fin.last N))] := fun i => by
        induction i with
        | zero => simp
        | succ i ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ih ⊢
          rcases ih with e | e | e | e <;> simp [e, f₁, f₂, f₃, f₄]
      have := key i
      simp only [List.mem_cons, List.not_mem_nil, or_false, hi] at this ⊢
      tauto
    · have key : ∀ i : ℕ, (X.map.rot ^ i) (p' 1 0) ∈ [p' 1 0, X.map.flip (p' 2 (Fin.last N)),
          X.map.flip (p' 3 (Fin.last N)), X.map.flip (p' 1 (Fin.last N))] := fun i => by
        induction i with
        | zero => simp
        | succ i ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ih ⊢
          rcases ih with e | e | e | e <;> simp [e, s₁, s₂, s₃, s₄]
      have := key i
      simp only [List.mem_cons, List.not_mem_nil, or_false, hi] at this ⊢
      tauto
  choose e he he' using hP.toIsPathSystem.exists_isEnd_face
  let base₂ : {b : X.Cell → X.Dart // ∀ f, X.map.face (b f) = f} :=
    ⟨fun f => if Y (ψ f) = none then e f else base'.1 f, fun f => by
      dsimp only
      split_ifs
      exacts [he' f, base'.2 f]⟩
  have hbase₂ : ∀ f, hP.toIsPathSystem.IsEnd (base₂.1 f) := fun f => by
    show hP.toIsPathSystem.IsEnd (if Y (ψ f) = none then e f else base'.1 f)
    split_ifs with hf'
    · exact he f
    · exact hend _ (by rw [hb f hf']; exact hbase _ hf')
  have hreb : ReadsBands k C X.map o' base' X.cells X.spine X.map o' base₂ id id 0 :=
    readsBands_rebase fun f hf' => (if_neg fun e' => hf' ((hA' f).2 e')).symm
  obtain ⟨T, -, hTb⟩ := hR.trans hA' X.reduces.mem_spine hreb
  have hsub : ∀ {Δ : Set E} {c : Fin 4}, (∀ x, M.edge x ∈ Δ ↔
      ∃ i, i ≠ c ∧ ∃ a, x = p i a ∨ x = M.flip (p i a)) → Δ ⊆ Γ := fun {Δ c} hΔ d hd => by
    obtain ⟨x, rfl⟩ := M.edge_surjective d
    obtain ⟨i, -, a, ha⟩ := (hΔ x).1 hd
    exact (h.edge_mem x).2 ⟨i, a, ha⟩
  obtain ⟨Γ₀', j', disc', h₀', hs₀', hm₀, hj₀, hd₀, hv₀⟩ :=
    hTb Y (fun _ => Iff.rfl) S Γ₀ j disc h₀ (hsub hΓ₀) hs₀
  obtain ⟨Γ₁', j₁', disc₁', h₁', hs₁', hm₁, hj₁, hd₁, hv₁⟩ :=
    hTb Y (fun _ => Iff.rfl) S Γ₁ (g ∘ j) disc h₁ (hsub hΓ₁) hs₁
  obtain ⟨g', hg', hgmap⟩ := X.exists_spineMap hX (hsub hΓ₀) (hsub hΓ₁) hg hm₀ hm₁
  obtain rfl : disc₁' = disc' := funext fun i =>
    Function.LeftInverse.injective hψ ((hd₁ i).trans (hd₀ i).symm)
  obtain rfl : j₁' = g' ∘ j' := funext fun b => hinj ((hj₁ b).trans
    ((congrArg g (hj₀ b)).symm.trans (hg' (j' b) (h₀'.cutRim.edge_rim b)).symm))
  have hcells : {f | Y (ψ f) = none} = X.cells := Set.ext fun f => (hA' f).symm
  have hmem : ∀ {Δ : Set E} {Δ' : Set X.Edge} {c : Fin 4},
      (∀ x, X.map.edge x ∈ Δ' ↔ M.edge (X.dartBelow x) ∈ Δ) →
      (∀ x, M.edge x ∈ Δ ↔ ∃ i, i ≠ c ∧ ∃ a, x = p i a ∨ x = M.flip (p i a)) →
      ∀ x, X.map.edge x ∈ Δ' ↔ ∀ a, x ≠ p' c a ∧ x ≠ X.map.flip (p' c a) := by
    intro Δ Δ' c hm hΔ x
    rw [hm, hΔ]
    constructor
    · rintro ⟨i, hi, a, ha⟩ b
      obtain rfl | rfl : x = p' i a ∨ x = X.map.flip (p' i a) :=
        ha.imp (fun e => hinj (e.trans (hp' i a).symm)) fun e => hinj (e.trans (hflip i a).symm)
      · exact ⟨fun e => hi (hP.toIsPathSystem.eq_of_eq e).1, hP.toIsPathSystem.ne_flip⟩
      · exact ⟨fun e => hP.toIsPathSystem.ne_flip e.symm,
          fun e => hi (hP.toIsPathSystem.eq_of_eq (X.map.flip.injective e)).1⟩
    · intro hne
      obtain ⟨i, a, rfl | rfl⟩ := hP.toIsPathSystem.eq_or_flip x
      · exact ⟨i, fun e => (hne a).1 (by rw [e]), a, Or.inl (hp' i a)⟩
      · exact ⟨i, fun e => (hne a).2 (by rw [e]), a, Or.inr (hflip i a)⟩
  have hgp' : ∀ a, g' (p' 0 a) = p' 0 a ∧ g' (p' 1 a) = p' 1 a ∧ g' (p' 2 a) = p' 3 a := by
    intro a
    have hΓ' : ∀ i, i ≠ 3 → X.map.edge (p' i a) ∈ Γ₀' := fun i hi => by
      rw [hm₀, Function.comp_apply, id_eq, hp', hΓ₀]
      exact ⟨i, hi, a, Or.inl rfl⟩
    refine ⟨?_, ?_, ?_⟩ <;> refine hinj ((hg' _ (hΓ' _ (by decide))).trans ?_) <;>
      simp only [hp', hgp a]
  have ht' : (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).inv.app
      (treeColour (leftDualColours (fun f => Y (ψ f))
        (X.map.face (X.map.flip (p' 1 (Fin.last N))))) ⊗ 𝟙_ (DrinfeldCenter C)) = t • 𝟙 _ := by
    set z := X.map.flip (p' 1 (Fin.last N))
    have hz : Y (ψ (X.map.face z)) = Y (M.face (M.flip (p 1 (Fin.last N)))) := by
      have e₁ : X.cellMap (M.face (X.dartBelow z)) = X.cellMap (ψ (X.map.face z)) :=
        (X.reduces.face_apply z).trans (hψ _).symm
      rw [hflip] at e₁
      rcases (hX₃ _ _).1 e₁ with e₂ | ⟨d, d', e₂, e₃, -⟩
      · rw [e₂]
      · rw [← e₂, ← e₃, show Y (M.face d.1) = none from d.2, show Y (M.face d'.1) = none from d'.2]
    rwa [show leftDualColours (fun f => Y (ψ f)) (X.map.face z) =
      leftDualColours Y (M.face (M.flip (p 1 (Fin.last N)))) from congrArg (Option.map _) hz]
  have hz₀ : stateNetEquiv k M o base Y r x ∈ fixedNets k M o base.1 (leftDualColours Y) :=
    stateNetEquiv_mem_fixedNets k M o base Y r hdim hx
  have e₀ := hv₀ gr θ r w ⟨_, hz₀⟩
  have e₁ := hv₁ gr θ r w ⟨_, hz₀⟩
  simp only [IsBandIn.bandNet, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply] at e₀ e₁
  rw [e₀, e₁]
  refine ((congrArg (w ^ _ * ·) ?_).trans (mul_left_comm _ _ _))
  exact hP.bandNet_eq_mul hdim hθ r hr hbase₂ (hmem hm₀ hΓ₀) (hmem hm₁ hΓ₁)
    (hcells ▸ hgmap) hgp' h₀' hs₀' h₁' hs₁' (b₀ := b₀)
    (by
      show X.map.vert ((g' ∘ j') b₀) ≠ X.map.vert (X.map.flip ((g' ∘ j') b₀))
      rw [Ne, X.reduces.vert_eq_iff, X.flip_apply,
        show X.dartBelow ((g' ∘ j') b₀) = g (j b₀) from hj₁ b₀]
      exact hb₀)
    ht' gr θ w (T _ _ ⟨_, hz₀⟩).2

end ShortProofs.TuraevViroExtended
