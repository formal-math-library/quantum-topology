import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.CubeStates
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.FactorizationSums
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.GluedRows

/-!
# The cube of a glued marking, resolution by resolution

A resolution of a glued marking is a pair of resolutions, the signs of the edges of its cube are
those of the second cube and those of the first twisted by the wide edges of the second. So the
sum of the maps into one resolution is the glued sum of the maps into the two.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open MatrixFactorization GradedFreeModule

namespace Marking

variable {b : ℕ} {D : VirtualTangleDiagram b} (μ : Marking D) (n : ℕ) {ε : Fin b → Bool}
  (hε : D.isInward = ε) (hμ : IsEmpty μ.MarklessCircle)

lemma eq_stateSummand_of_eq {i : ℤ} (y : μ.Summand n i) {s : Finset (Fin D.numCrossings)}
    (h : height D s = i) (hs : y.1.1 = s) : y = μ.stateSummand n s i h :=
  Prod.ext (Subtype.ext hs) (funext fun f => hμ.elim f)

/-- The chains of a resolution in a term of the cube, zero if it is of another height. -/
def stateChainsProj (i : ℤ) (s : Finset (Fin D.numCrossings)) :
    (μ.chains n hε i).Carrier →ₗ[MvPolynomial (Fin b) ℚ]
      (koszulModule μ.InternalMark (Fin b) fun _ : Finset (Fin μ.numRows) => (0 : ℤ)).Carrier :=
  if h : height D s = i then
    LinearMap.proj (R := MvPolynomial (Fin b) ℚ)
      (φ := fun _ : μ.Summand n i => Finset (Fin μ.numRows) → μ.Ring) (μ.stateSummand n s i h)
  else 0

lemma stateChainsProj_apply {i : ℤ} {s : Finset (Fin D.numCrossings)} (h : height D s = i)
    (v : (μ.chains n hε i).Carrier) :
    μ.stateChainsProj n hε hμ i s v = v (μ.stateSummand n s i h) :=
  LinearMap.congr_fun (show μ.stateChainsProj n hε hμ i s =
    LinearMap.proj (R := MvPolynomial (Fin b) ℚ)
    (φ := fun _ : μ.Summand n i => Finset (Fin μ.numRows) → μ.Ring) (μ.stateSummand n s i h) from
      dif_pos h) v

lemma stateChainsProj_of_ne {i : ℤ} {s : Finset (Fin D.numCrossings)} (h : height D s ≠ i) :
    μ.stateChainsProj n hε hμ i s = 0 :=
  dif_neg h

/-- The map at a crossing as a map over the boundary points. -/
abbrev stateEdgeLinear (s : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings) :
    (koszulModule μ.InternalMark (Fin b) fun _ : Finset (Fin μ.numRows) => (0 : ℤ)).Carrier
      →ₗ[MvPolynomial (Fin b) ℚ]
    (koszulModule μ.InternalMark (Fin b) fun _ : Finset (Fin μ.numRows) => (0 : ℤ)).Carrier :=
  (μ.neighbourMap n s c).restrictScalars (MvPolynomial (Fin b) ℚ)

/-- The edges into a resolution sum to the differential of the cube followed by the projection. -/
lemma sum_edge_stateChainsProj (i : ℤ) (s : Finset (Fin D.numCrossings)) :
    (∑ c, if EndsAt D s c then
      edgeSign D s c •
        (μ.stateEdgeLinear n s c ∘ₗ μ.stateChainsProj n hε hμ i (symmDiff s {c})) else 0) =
      μ.stateChainsProj n hε hμ (i + 1) s ∘ₗ μ.cubeMap n hε i := by
  by_cases hs : height D s = i + 1
  · refine LinearMap.ext fun v => ?_
    refine Eq.trans ?_ (μ.stateChainsProj_apply n hε hμ hs _).symm
    refine Eq.trans ?_ (μ.cubeMap_apply n hε i v _).symm
    refine (LinearMap.sum_apply _ _ _).trans (Finset.sum_congr rfl fun c _ => ?_)
    by_cases h : EndsAt D s c
    · refine (LinearMap.congr_fun (if_pos h) v).trans (Eq.trans ?_ (dif_pos h).symm)
      have hh : height D (symmDiff s {c}) = i := by linarith [height_symmDiff h]
      exact congrArg (fun g : Finset (Fin μ.numRows) → μ.Ring =>
        edgeSign D s c • μ.neighbourMap n s c g)
        (μ.stateChainsProj_apply n hε hμ hh v)
    · refine (LinearMap.congr_fun (if_neg h) v).trans (Eq.trans ?_ (dif_neg h).symm)
      rfl
  · rw [μ.stateChainsProj_of_ne n hε hμ hs, LinearMap.zero_comp]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases h : EndsAt D s c
    · rw [if_pos h, μ.stateChainsProj_of_ne n hε hμ fun e => hs (by linarith [height_symmDiff h]),
        LinearMap.comp_zero, smul_zero]
    · rw [if_neg h]

/-- The height of a resolution has the parity of its number of wide edges. -/
lemma negOnePow_height (s : Finset (Fin D.numCrossings)) :
    (height D s).negOnePow = (-1 : ℤˣ) ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp [height]
  | insert a s ha ih =>
    rw [height, Finset.sum_insert ha, Int.negOnePow_add, Finset.card_insert_of_notMem ha, pow_succ,
      mul_comm, ← height, ih]
    split_ifs <;> simp

end Marking

open Marking Gluing

namespace GluedMarking

variable {b₁ b₂ b : ℕ} {D₁ : VirtualTangleDiagram b₁} {D₂ : VirtualTangleDiagram b₂}
  {D : VirtualTangleDiagram b} {ι : Type} {μ₁ : Marking D₁} {μ₂ : Marking D₂} {μ : Marking D}
  (G : GluedMarking ι μ₁ μ₂ μ)

lemma crossing_cases {P : Fin D.numCrossings → Prop} (hl : ∀ c, P (G.leftCrossing c))
    (hr : ∀ c, P (G.rightCrossing c)) (c : Fin D.numCrossings) : P c := by
  obtain ⟨c, rfl⟩ := (finCongr G.numCrossings_eq).surjective c
  exact Fin.addCases hl hr c

lemma sum_crossing {A : Type*} [AddCommMonoid A] (f : Fin D.numCrossings → A) :
    ∑ c, f c = ∑ c, f (G.leftCrossing c) + ∑ c, f (G.rightCrossing c) := by
  rw [← (finCongr G.numCrossings_eq).sum_comp, Fin.sum_univ_add]

lemma leftCrossing_injective : Function.Injective G.leftCrossing :=
  (finCongr G.numCrossings_eq).injective.comp (Fin.castAdd_injective _ _)

lemma rightCrossing_injective : Function.Injective G.rightCrossing :=
  (finCongr G.numCrossings_eq).injective.comp (Fin.natAdd_injective _ _)

lemma leftCrossing_ne (c : Fin D₁.numCrossings) (c' : Fin D₂.numCrossings) :
    G.leftCrossing c ≠ G.rightCrossing c' := fun h => by
  have := congrArg Fin.val h
  simp [leftCrossing, rightCrossing] at this
  omega

/-- The resolution of the first diagram in one of the glued diagram. -/
def leftState (s : Finset (Fin D.numCrossings)) : Finset (Fin D₁.numCrossings) :=
  Finset.univ.filter fun c => G.leftCrossing c ∈ s

/-- The resolution of the second diagram in one of the glued diagram. -/
def rightState (s : Finset (Fin D.numCrossings)) : Finset (Fin D₂.numCrossings) :=
  Finset.univ.filter fun c => G.rightCrossing c ∈ s

lemma mem_leftState {s : Finset (Fin D.numCrossings)} {c : Fin D₁.numCrossings} :
    c ∈ G.leftState s ↔ G.leftCrossing c ∈ s := by
  simp [leftState]

lemma mem_rightState {s : Finset (Fin D.numCrossings)} {c : Fin D₂.numCrossings} :
    c ∈ G.rightState s ↔ G.rightCrossing c ∈ s := by
  simp [rightState]

lemma state_leftState_rightState (s : Finset (Fin D.numCrossings)) :
    G.state (G.leftState s) (G.rightState s) = s := by
  ext c
  exact G.crossing_cases (P := fun c => c ∈ G.state (G.leftState s) (G.rightState s) ↔ c ∈ s)
    (fun c => G.mem_state_left.trans G.mem_leftState)
    (fun c => G.mem_state_right.trans G.mem_rightState) c

variable (s₁ : Finset (Fin D₁.numCrossings)) (s₂ : Finset (Fin D₂.numCrossings))

lemma leftState_state : G.leftState (G.state s₁ s₂) = s₁ :=
  Finset.ext fun _ => G.mem_leftState.trans G.mem_state_left

lemma rightState_state : G.rightState (G.state s₁ s₂) = s₂ :=
  Finset.ext fun _ => G.mem_rightState.trans G.mem_state_right

lemma symmDiff_state_left (c : Fin D₁.numCrossings) :
    symmDiff (G.state s₁ s₂) {G.leftCrossing c} = G.state (symmDiff s₁ {c}) s₂ := by
  refine Finset.ext fun e => ?_
  induction e using G.crossing_cases with
  | hl e =>
    rw [Finset.mem_symmDiff, G.mem_state_left, G.mem_state_left, Finset.mem_symmDiff,
      Finset.mem_singleton, Finset.mem_singleton, G.leftCrossing_injective.eq_iff]
  | hr e =>
    rw [Finset.mem_symmDiff, G.mem_state_right, G.mem_state_right, Finset.mem_singleton]
    exact ⟨fun h => h.elim And.left fun h' => absurd h'.1 (G.leftCrossing_ne c e).symm,
      fun h => Or.inl ⟨h, (G.leftCrossing_ne c e).symm⟩⟩

lemma symmDiff_state_right (c : Fin D₂.numCrossings) :
    symmDiff (G.state s₁ s₂) {G.rightCrossing c} = G.state s₁ (symmDiff s₂ {c}) := by
  refine Finset.ext fun e => ?_
  induction e using G.crossing_cases with
  | hl e =>
    rw [Finset.mem_symmDiff, G.mem_state_left, G.mem_state_left, Finset.mem_singleton]
    exact ⟨fun h => h.elim And.left fun h' => absurd h'.1 (G.leftCrossing_ne e c),
      fun h => Or.inl ⟨h, G.leftCrossing_ne e c⟩⟩
  | hr e =>
    rw [Finset.mem_symmDiff, G.mem_state_right, G.mem_state_right, Finset.mem_symmDiff,
      Finset.mem_singleton, Finset.mem_singleton, G.rightCrossing_injective.eq_iff]

lemma endsAt_left (c : Fin D₁.numCrossings) :
    Marking.EndsAt D (G.state s₁ s₂) (G.leftCrossing c) ↔ Marking.EndsAt D₁ s₁ c :=
  iff_congr G.mem_state_left (by rw [G.isPositive_left])

lemma endsAt_right (c : Fin D₂.numCrossings) :
    Marking.EndsAt D (G.state s₁ s₂) (G.rightCrossing c) ↔ Marking.EndsAt D₂ s₂ c :=
  iff_congr G.mem_state_right (by rw [G.isPositive_right])

lemma edgeSign_left (c : Fin D₁.numCrossings) :
    edgeSign D (G.state s₁ s₂) (G.leftCrossing c) =
      edgeSign D₁ s₁ c * ((-1 : ℤˣ) ^ s₂.card : ℤˣ).val := by
  have h : (G.state s₁ s₂).filter (fun a => G.leftCrossing c < a) =
      G.state (s₁.filter fun a => c < a) s₂ := by
    refine Finset.ext fun e => ?_
    induction e using G.crossing_cases with
    | hl e =>
      rw [Finset.mem_filter, G.mem_state_left, G.mem_state_left, Finset.mem_filter]
      simp [leftCrossing, ← Fin.val_fin_lt]
    | hr e =>
      rw [Finset.mem_filter, G.mem_state_right, G.mem_state_right]
      simp only [leftCrossing, rightCrossing, ← Fin.val_fin_lt, finCongr_apply, Fin.val_cast,
        Fin.val_castAdd, Fin.val_natAdd, and_iff_left_iff_imp]
      omega
  rw [edgeSign, edgeSign, h, G.card_state, pow_add, Units.val_mul]

lemma edgeSign_right (c : Fin D₂.numCrossings) :
    edgeSign D (G.state s₁ s₂) (G.rightCrossing c) = edgeSign D₂ s₂ c := by
  have h : (G.state s₁ s₂).filter (fun a => G.rightCrossing c < a) =
      G.state ∅ (s₂.filter fun a => c < a) := by
    refine Finset.ext fun e => ?_
    induction e using G.crossing_cases with
    | hl e =>
      rw [Finset.mem_filter, G.mem_state_left, G.mem_state_left]
      simp only [leftCrossing, rightCrossing, ← Fin.val_fin_lt, finCongr_apply, Fin.val_cast,
        Fin.val_castAdd, Fin.val_natAdd, Finset.notMem_empty, iff_false, not_and]
      omega
    | hr e =>
      rw [Finset.mem_filter, G.mem_state_right, G.mem_state_right, Finset.mem_filter]
      simp [rightCrossing, ← Fin.val_fin_lt]
  rw [edgeSign, edgeSign, h, G.card_state, Finset.card_empty, Nat.zero_add]

/-! ### The maps into one resolution -/

variable (n : ℕ) {ε₁ : Fin b₁ → Bool} {ε₂ : Fin b₂ → Bool} {ε : Fin b → Bool}
  (hε₁ : D₁.isInward = ε₁) (hε₂ : D₂.isInward = ε₂) (hε : D.isInward = ε)

/-- The glued map of chains as a map of groups. -/
def gluedHom :
    ((koszulModule μ₁.InternalMark (Fin b₁) fun _ : Finset (Fin μ₁.numRows) => (0 : ℤ)).Index ×
        (koszulModule μ₂.InternalMark (Fin b₂) fun _ : Finset (Fin μ₂.numRows) => (0 : ℤ)).Index →₀
      MvPolynomial ι (MvPolynomial (Fin b) ℚ)) →+ (Finset (Fin μ.numRows) → μ.Ring) :=
  AddMonoidHom.mk' (G.gluedMap n hε₁ hε₂ hε) fun u v =>
    (congrArg (relabel (renameEquiv (MvPolynomial (Fin b) ℚ) G.mark) G.rowEquiv)
      (map_add (assemble (G.data n hε₁ hε₂ hε)) u v)).trans (map_add _ _ _)

section Tensor

variable {M : GradedFreeModule (Fin b₁)} {M' : GradedFreeModule (Fin b₂)}

/-- Two maps to the chains of resolutions, glued. -/
def gluedTensor
    (P : M.Carrier →ₗ[MvPolynomial (Fin b₁) ℚ]
      (koszulModule μ₁.InternalMark (Fin b₁) fun _ : Finset (Fin μ₁.numRows) => (0 : ℤ)).Carrier)
    (Q : M'.Carrier →ₗ[MvPolynomial (Fin b₂) ℚ]
      (koszulModule μ₂.InternalMark (Fin b₂) fun _ : Finset (Fin μ₂.numRows) => (0 : ℤ)).Carrier) :
    (M.Index × M'.Index →₀ MvPolynomial ι (MvPolynomial (Fin b) ℚ)) →+
      (Finset (Fin μ.numRows) → μ.Ring) :=
  (G.gluedHom n hε₁ hε₂ hε).comp
    (tensorMap (G.data n hε₁ hε₂ hε).left (G.data n hε₁ hε₂ hε).right P Q).toAddMonoidHom

variable (P P' : M.Carrier →ₗ[MvPolynomial (Fin b₁) ℚ]
    (koszulModule μ₁.InternalMark (Fin b₁) fun _ : Finset (Fin μ₁.numRows) => (0 : ℤ)).Carrier)
  (Q Q' : M'.Carrier →ₗ[MvPolynomial (Fin b₂) ℚ]
    (koszulModule μ₂.InternalMark (Fin b₂) fun _ : Finset (Fin μ₂.numRows) => (0 : ℤ)).Carrier)
  (v : M.Index × M'.Index →₀ MvPolynomial ι (MvPolynomial (Fin b) ℚ))

lemma gluedTensor_apply :
    G.gluedTensor n hε₁ hε₂ hε P Q v = G.gluedMap n hε₁ hε₂ hε
      (tensorMap (G.data n hε₁ hε₂ hε).left (G.data n hε₁ hε₂ hε).right P Q v) :=
  rfl

/-- Gluing is additive in the first map. -/
def gluedTensorLeft :
    (M.Carrier →ₗ[MvPolynomial (Fin b₁) ℚ]
      (koszulModule μ₁.InternalMark (Fin b₁) fun _ : Finset (Fin μ₁.numRows) => (0 : ℤ)).Carrier)
      →+ (Finset (Fin μ.numRows) → μ.Ring) :=
  AddMonoidHom.mk' (fun P => G.gluedTensor n hε₁ hε₂ hε P Q v) fun P P' => by
    show G.gluedHom n hε₁ hε₂ hε (tensorMap _ _ (P + P') Q v) = _
    rw [tensorMap_add_left]
    exact map_add (G.gluedHom n hε₁ hε₂ hε) _ _

/-- Gluing is additive in the second map. -/
def gluedTensorRight :
    (M'.Carrier →ₗ[MvPolynomial (Fin b₂) ℚ]
      (koszulModule μ₂.InternalMark (Fin b₂) fun _ : Finset (Fin μ₂.numRows) => (0 : ℤ)).Carrier)
      →+ (Finset (Fin μ.numRows) → μ.Ring) :=
  AddMonoidHom.mk' (fun Q => G.gluedTensor n hε₁ hε₂ hε P Q v) fun Q Q' => by
    show G.gluedHom n hε₁ hε₂ hε (tensorMap _ _ P (Q + Q') v) = _
    rw [tensorMap_add_right]
    exact map_add (G.gluedHom n hε₁ hε₂ hε) _ _

lemma gluedTensor_zero_right :
    G.gluedTensor n hε₁ hε₂ hε (M' := M') P 0 v = 0 :=
  (G.gluedTensorRight n hε₁ hε₂ hε P v).map_zero

lemma neighbourMap_gluedTensor (c : Fin D₁.numCrossings) :
    μ.neighbourMap n (G.state s₁ s₂) (G.leftCrossing c) (G.gluedTensor n hε₁ hε₂ hε P Q v) =
      G.gluedTensor n hε₁ hε₂ hε (μ₁.stateEdgeLinear n s₁ c ∘ₗ P) Q v := by
  rw [gluedTensor_apply, gluedTensor_apply]
  refine (G.neighbourMap_gluedMap n s₁ s₂ hε₁ hε₂ hε c _).trans ?_
  have h := LinearMap.congr_fun (tensorMap_comp (G.data n hε₁ hε₂ hε).left
    (G.data n hε₁ hε₂ hε).right P
    (μ₁.stateEdgeLinear n s₁ c) Q LinearMap.id) v
  rw [LinearMap.id_comp] at h
  rw [← h]
  rfl

lemma neighbourMap_gluedTensor' (c : Fin D₂.numCrossings) :
    μ.neighbourMap n (G.state s₁ s₂) (G.rightCrossing c) (G.gluedTensor n hε₁ hε₂ hε P Q v) =
      G.gluedTensor n hε₁ hε₂ hε P (μ₂.stateEdgeLinear n s₂ c ∘ₗ Q) v := by
  rw [gluedTensor_apply, gluedTensor_apply]
  refine (G.neighbourMap_gluedMap' n s₁ s₂ hε₁ hε₂ hε c _).trans ?_
  have h := LinearMap.congr_fun (tensorMap_comp (G.data n hε₁ hε₂ hε).left
    (G.data n hε₁ hε₂ hε).right P
    LinearMap.id Q (μ₂.stateEdgeLinear n s₂ c)) v
  rw [LinearMap.id_comp] at h
  rw [← h]
  rfl

lemma sum_edge_left (P : Finset (Fin D₁.numCrossings) → (M.Carrier →ₗ[MvPolynomial (Fin b₁) ℚ]
    (koszulModule μ₁.InternalMark (Fin b₁) fun _ : Finset (Fin μ₁.numRows) => (0 : ℤ)).Carrier)) :
    (∑ c, if Marking.EndsAt D₁ s₁ c then edgeSign D₁ s₁ c •
      μ.neighbourMap n (G.state s₁ s₂) (G.leftCrossing c)
        (G.gluedTensor n hε₁ hε₂ hε (P (symmDiff s₁ {c})) Q v) else 0) =
      G.gluedTensor n hε₁ hε₂ hε (∑ c, if Marking.EndsAt D₁ s₁ c then
        edgeSign D₁ s₁ c • (μ₁.stateEdgeLinear n s₁ c ∘ₗ P (symmDiff s₁ {c})) else 0) Q v := by
  refine Eq.trans ?_ (map_sum (G.gluedTensorLeft n hε₁ hε₂ hε Q v) _ _).symm
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : Marking.EndsAt D₁ s₁ c
  · rw [if_pos h, if_pos h, map_zsmul, G.neighbourMap_gluedTensor]
    rfl
  · rw [if_neg h, if_neg h, map_zero]

lemma sum_edge_right (Q : Finset (Fin D₂.numCrossings) → (M'.Carrier →ₗ[MvPolynomial (Fin b₂) ℚ]
    (koszulModule μ₂.InternalMark (Fin b₂) fun _ : Finset (Fin μ₂.numRows) => (0 : ℤ)).Carrier)) :
    (∑ c, if Marking.EndsAt D₂ s₂ c then edgeSign D₂ s₂ c •
      μ.neighbourMap n (G.state s₁ s₂) (G.rightCrossing c)
        (G.gluedTensor n hε₁ hε₂ hε P (Q (symmDiff s₂ {c})) v) else 0) =
      G.gluedTensor n hε₁ hε₂ hε P (∑ c, if Marking.EndsAt D₂ s₂ c then
        edgeSign D₂ s₂ c • (μ₂.stateEdgeLinear n s₂ c ∘ₗ Q (symmDiff s₂ {c})) else 0) v := by
  refine Eq.trans ?_ (map_sum (G.gluedTensorRight n hε₁ hε₂ hε P v) _ _).symm
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : Marking.EndsAt D₂ s₂ c
  · rw [if_pos h, if_pos h, map_zsmul, G.neighbourMap_gluedTensor']
    rfl
  · rw [if_neg h, if_neg h, map_zero]

end Tensor

variable (i j : ℤ) (v : (μ₁.chains n hε₁ i).Index × (μ₂.chains n hε₂ j).Index →₀
  MvPolynomial ι (MvPolynomial (Fin b) ℚ))

/-- The chains of a pair of resolutions, glued. -/
def pairValue (s₁ : Finset (Fin D₁.numCrossings)) (s₂ : Finset (Fin D₂.numCrossings)) :
    Finset (Fin μ.numRows) → μ.Ring :=
  G.gluedTensor n hε₁ hε₂ hε (μ₁.stateChainsProj n hε₁ G.markless_left i s₁)
    (μ₂.stateChainsProj n hε₂ G.markless_right j s₂) v

/-- The edges into a resolution of the glued diagram are those of the two. -/
lemma sum_edge_pairValue (s : Finset (Fin D.numCrossings)) :
    (∑ c, if Marking.EndsAt D s c then edgeSign D s c • μ.neighbourMap n s c
      (G.pairValue n hε₁ hε₂ hε i j v (G.leftState (symmDiff s {c}))
        (G.rightState (symmDiff s {c}))) else 0) =
      (j.negOnePow : ℤ) • G.gluedTensor n hε₁ hε₂ hε
          (μ₁.stateChainsProj n hε₁ G.markless_left (i + 1) (G.leftState s) ∘ₗ μ₁.cubeMap n hε₁ i)
          (μ₂.stateChainsProj n hε₂ G.markless_right j (G.rightState s)) v +
        G.gluedTensor n hε₁ hε₂ hε (μ₁.stateChainsProj n hε₁ G.markless_left i (G.leftState s))
          (μ₂.stateChainsProj n hε₂ G.markless_right (j + 1) (G.rightState s) ∘ₗ μ₂.cubeMap n hε₂ j)
          v := by
  obtain ⟨l, r, rfl⟩ : ∃ l r, G.state l r = s :=
    ⟨_, _, G.state_leftState_rightState s⟩
  rw [G.sum_crossing, G.leftState_state, G.rightState_state,
    ← μ₁.sum_edge_stateChainsProj n hε₁ G.markless_left i l,
    ← μ₂.sum_edge_stateChainsProj n hε₂ G.markless_right j r,
    ← G.sum_edge_left, ← G.sum_edge_right, Finset.smul_sum]
  refine congrArg₂ (fun a b : Finset (Fin μ.numRows) → μ.Ring => a + b)
    (Finset.sum_congr rfl fun c _ => ?_) (Finset.sum_congr rfl fun c _ => ?_)
  · rw [G.symmDiff_state_left, G.leftState_state, G.rightState_state, G.edgeSign_left]
    by_cases h : Marking.EndsAt D₁ l c
    · rw [if_pos h, if_pos ((G.endsAt_left l r c).2 h)]
      by_cases hr : height D₂ r = j
      · rw [smul_smul, mul_comm (j.negOnePow : ℤ),
          show j.negOnePow = (-1 : ℤˣ) ^ r.card from
            (congrArg Int.negOnePow hr).symm.trans (negOnePow_height r)]
        rfl
      · rw [pairValue, μ₂.stateChainsProj_of_ne n hε₂ G.markless_right hr,
          G.gluedTensor_zero_right n hε₁ hε₂ hε, map_zero, smul_zero, smul_zero, smul_zero]
    · rw [if_neg h, if_neg fun h' => h ((G.endsAt_left l r c).1 h'), smul_zero]
  · rw [G.symmDiff_state_right, G.leftState_state, G.rightState_state, G.edgeSign_right]
    exact if_congr (G.endsAt_right l r c) rfl rfl

end GluedMarking

end Canon.LinkHomology.KhovanovRozansky

end
