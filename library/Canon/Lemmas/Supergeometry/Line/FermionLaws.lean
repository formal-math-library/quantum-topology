import Canon.Lemmas.Supergeometry.EqOnBases
import Canon.Lemmas.Supergeometry.Line.EndPoints
import Canon.Lemmas.Supergeometry.Line.TimeSquare

/-!
# Insertions in the Clifford twist

## Main results

* `Supermanifold.FreeFermions.hasDegree_insert`: the degree of an insertion is the number of frames.
* `Supermanifold.FreeFermions.hasBasesOf`: insertions in different components contain a basis near
  every parameter.
* `Supermanifold.FreeFermions.insert_nil`: the vacuum of an identity bordism is the unit.
* `Supermanifold.FreeFermions.exists_glue_self`: the square of an insertion is locally constant.
-/

open TopologicalSpace Set Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

open LineFamily LineBordism LineBordism.Over ModuleSheaf

namespace LineTwist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type u}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X]
  {S : Supermanifold.{u}} (T : LineTwist I X) {A₀ A₁ : LineObject.Over I X S}
  (B : LineBordism.Over A₀ A₁) {U : Opens S.space}

/-- The algebra of the incoming object acts from the right. -/
theorem glue_reflLeft_assoc (x : (T.obj B).sections U) (a b : (T.obj (refl A₀)).sections U) :
    (T.glue (.reflLeft B)).app U ((T.glue (.reflLeft B)).app U x a) b =
      (T.glue (.reflLeft B)).app U x ((T.glue (.reflRight (refl A₀))).app U a b) :=
  (T.glue_assoc (.reflRight (refl A₀)) (.reflLeft B) (.reflLeft B) (.reflLeft B) (Germ.comp_id _)
    ((congrArg _ (outgoing_refl_comp A₀.1)).trans ((Germ.comp_id _).trans (Germ.id_comp _).symm))
      (Germ.id_comp _).symm U b a x).symm

/-- The algebra of the outgoing object acts from the left. -/
theorem glue_reflRight_assoc (a b : (T.obj (refl A₁)).sections U) (x : (T.obj B).sections U) :
    (T.glue (.reflRight B)).app U a ((T.glue (.reflRight B)).app U b x) =
      (T.glue (.reflRight B)).app U ((T.glue (.reflRight (refl A₁))).app U a b) x :=
  T.glue_assoc (.reflRight B) (.reflRight B) (.reflRight (refl A₁)) (.reflRight B) (Germ.id_comp _)
    ((Germ.id_comp _).trans (Germ.comp_id _).symm)
      ((Germ.comp_id _).symm.trans (congrArg _ (outgoing_refl_comp A₁.1).symm)) U x b a

end LineTwist

namespace LineBordism.MovingFrame

variable {S : Supermanifold.{0}} {Y₀ Y₁ : LineObject S} {B : LineBordism Y₀ Y₁} {k : ℕ} {n : ℤ}
  {U : Opens S.space}

/-- The opposite of a moving frame. -/
instance : Neg (B.MovingFrame k U) where
  neg p := (p.1, ⟨⟨fun s => (-(p.2.1 s).1, (p.2.1 s).2), (continuous_neg.comp
    (continuous_fst.comp p.2.1.continuous)).prodMk (continuous_snd.comp p.2.1.continuous)⟩, p.2.2⟩)

theorem toSpin_neg (p : B.MovingFrame k U) (s : U) :
    ((-p).2.1 s).toSpin = -(p.2.1 s).toSpin :=
  Frame.toSpin_neg _

theorem piece_neg (p : B.MovingFrame n.natAbs U) (s : U) : (-p).piece s = -p.piece s :=
  congrArg (Sigma.mk p.1) (congrArg ConnectedComponents.mk (Subtype.ext (p.toSpin_neg s)))

theorem wedge_neg (L : List (B.MovingFrame n.natAbs U)) (s : U) :
    wedge (L.map Neg.neg) s = (-1 : ℝ) ^ L.length • wedge L s := by
  refine (congrArg (Fock.Pieces.toSpace _) ?_).trans (map_smul _ _ _)
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.map_cons, Fock.wedge_cons, ih, piece_neg, Fock.Chain.of_neg, map_neg, neg_mul,
      mul_smul_comm, Fock.wedge_cons, List.length_cons, pow_succ, mul_neg_one, neg_smul]

theorem wedge_append_singleton (L : List (B.MovingFrame n.natAbs U)) (p : B.MovingFrame n.natAbs U)
    (s : U) : wedge (L ++ [p]) s = (-1 : ℝ) ^ L.length • wedge (p :: L) s :=
  (congrArg (Fock.Pieces.toSpace _) (Fock.wedge_append_singleton _ L p)).trans (map_smul _ _ _)

end LineBordism.MovingFrame

/-- On the positive side of an object the time is a square, with the sign of the direction. -/
theorem LineObject.eventually_isSquare {S : Supermanifold.{0}} {Y : LineObject S}
    {c : LineChart Y.total} (hc : c ∈ Y.atlas) {y : range Y.incl} (hy : y.1 ∈ c.domain) :
    ∀ᶠ x in 𝓝 y.1, x ∈ Y.plus → ∃ (W : Opens Y.total.space) (h : W ≤ c.domain), x ∈ W ∧
      IsSquare ((Y.direction y : ℤ) • Y.total.restrict h c.coords.time) := by
  filter_upwards [Y.eventually_mem_side_iff hc y hy, c.domain.2.mem_nhds hy] with x hx hxc hx'
  exact c.exists_isSquare hxc (hx.1.1 hx')

namespace FreeFermions

open MovingFrame

variable {n : ℤ} {T : LineTwist 𝓘(ℝ, PUnit.{1}) PUnit.{1}} (F : FreeFermions n T)
  {S : Supermanifold.{0}} {A A₀ A₁ : LineObject.ToPoint S} (B : LineBordism.Over A₀ A₁)
  {U : Opens S.space} {s : S.space}

theorem insert_eq_sum {ι : Type} [Fintype ι] {c : ι → ℝ} {L' : List (B.MovingFrame n.natAbs U)}
    {L : ι → List (B.MovingFrame n.natAbs U)} (h : ∀ s, wedge L' s = ∑ i, c i • wedge (L i) s) :
    F.insert B L' = ∑ i, c i • F.insert B (L i) := by
  have key := F.sum_insert B (ι := Option ι) (fun i => i.elim (-1) c) (fun i => i.elim L' L)
    fun s => by
      have h := congrArg (B.fockEquiv n s.1) (h s)
      simp only [map_sum, map_smul, fockEquiv_wedge] at h
      simp [Fintype.sum_option, h]
  rw [Fintype.sum_option] at key
  simpa [neg_add_eq_zero] using key

theorem insert_eq_smul {c : ℝ} {L' L : List (B.MovingFrame n.natAbs U)}
    (h : ∀ s, wedge L' s = c • wedge L s) : F.insert B L' = c • F.insert B L := by
  have key := F.insert_eq_sum B (ι := Fin 1) (c := fun _ => c) (L' := L') (L := fun _ => L)
    fun s => by simpa using h s
  simpa using key

theorem isBasis_of_wedge {ι : Type} [Fintype ι] {L : ι → List (B.MovingFrame n.natAbs U)}
    (h : ∀ t : U, ∃ b : Basis ι ℝ (B.Fock n t.1), ∀ i, b i = wedge (L i) t) :
    (T.obj B).IsBasis fun i => F.insert B (L i) :=
  F.isBasis_insert B L fun t => _root_.exists_basis (B.fockEquiv n t.1).symm (fun i =>
    (LinearEquiv.symm_apply_eq _).2 (fockEquiv_wedge (L i) t).symm) (h t)

/-- The grading involution negates the frames. -/
theorem parity_insert (L : List (B.MovingFrame n.natAbs U)) :
    (T.obj B).parity U (F.insert B L) = F.insert B (L.map Neg.neg) := by
  refine (T.map_flip B.flip rfl U (F.insert B L)).symm.trans
    (((T.obj B).restrict_refl _ _).symm.trans
      (F.map_insert B.flip (U := U) (U' := U) le_rfl (L.map Neg.neg) L ?_))
  refine List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun p _ =>
    (isImage_iff B.flip.isIsometric).2 ⟨rfl, fun s t e => ?_⟩)
  obtain rfl : s = t := Subtype.ext e
  exact (congrArg _ (p.toSpin_neg s)).trans ((Spin.map_flip _ _).trans (neg_neg _))

/-- The degree of an insertion is the number of frames. -/
theorem hasDegree_insert (L : List (B.MovingFrame n.natAbs U)) :
    (T.obj B).HasDegree (F.insert B L) L.length :=
  (F.parity_insert B L).trans
    ((F.insert_eq_smul B (wedge_neg L)).trans (Fock.Pieces.neg_one_pow_zsmul _ _).symm)

theorem insert_append (L : List (B.MovingFrame n.natAbs U)) (p : B.MovingFrame n.natAbs U) :
    F.insert B (L ++ [p]) = (-1 : ℝ) ^ L.length • F.insert B (p :: L) :=
  F.insert_eq_smul B (wedge_append_singleton L p)

/-- Near every parameter insertions in different components contain a basis, also if one asks for
images under an isometry. -/
theorem hasBasesOf_isImage {Y₀ Y₁ : LineObject S} {C : LineBordism Y₀ Y₁} {φ : Germ B.core C.core}
    (hφ : IsIsometricGerm (.id S) B.family C.family φ) {P : ∀ N ≤ U, (T.obj B).sections N → Prop}
    (h : ∀ N (hN : N ≤ U) L (M : List (C.MovingFrame n.natAbs N)),
      List.Forall₂ (IsImage (.id S) φ) L M →
        (∀ s : N, LinearIndependent ℝ fun i => (L.get i).coeff s) → P N hN (F.insert B L)) :
    (T.obj B).HasBasesOf U P := fun s hs => by
  have h' := exists_basis_isImage hφ n hs
  obtain ⟨N, hN, ι, _, L, M, hs, hL, hb⟩ := h'
  exact ⟨N, hN, ι, _, _, hs, F.isBasis_of_wedge B hb,
    fun i => h N hN _ _ (hL i) fun t => linearIndependent_of_basis (hb t) i⟩

/-- Near every parameter insertions in different components contain a basis. -/
theorem hasBasesOf {P : ∀ N ≤ U, (T.obj B).sections N → Prop}
    (h : ∀ N (hN : N ≤ U) (L : List (B.MovingFrame n.natAbs N)),
      (∀ s : N, LinearIndependent ℝ fun i => (L.get i).coeff s) → P N hN (F.insert B L)) :
    (T.obj B).HasBasesOf U P :=
  F.hasBasesOf_isImage B (isIsometricGerm_id B.family B.core) fun N hN L _ _ => h N hN L

theorem glue_insert_right (L : List (B.MovingFrame n.natAbs U))
    {M : List ((refl A₀).MovingFrame n.natAbs U)} {M' : List (B.MovingFrame n.natAbs U)}
    (hM : List.Forall₂ (IsImage (.id S) (Gluing.reflLeft B).first) M M')
    (h : ∀ s : U, LinearIndependent ℝ fun i => ((L ++ M').get i).coeff s) :
    (T.glue (.reflLeft B)).app U (F.insert B L) (F.insert (refl A₀) M) = F.insert B (L ++ M') :=
  F.glue_insert (.reflLeft B) L M L M' (List.forall₂_same.2 fun p _ => p.isImage_self rfl) hM h

theorem glue_insert_left {M : List ((refl A₁).MovingFrame n.natAbs U)}
    {M' : List (B.MovingFrame n.natAbs U)}
    (hM : List.Forall₂ (IsImage (.id S) (Gluing.reflRight B).second) M M')
    (L : List (B.MovingFrame n.natAbs U))
    (h : ∀ s : U, LinearIndependent ℝ fun i => ((M' ++ L).get i).coeff s) :
    (T.glue (.reflRight B)).app U (F.insert (refl A₁) M) (F.insert B L) = F.insert B (M' ++ L) :=
  F.glue_insert (.reflRight B) M L M' L hM (List.forall₂_same.2 fun p _ => p.isImage_self rfl) h

theorem insert_cons {p : (refl A).MovingFrame n.natAbs U}
    {L : List ((refl A).MovingFrame n.natAbs U)}
    (h : ∀ s : U, LinearIndependent ℝ fun i => ((p :: L).get i).coeff s) :
    F.insert (refl A) (p :: L) =
      (T.glue (.reflRight (refl A))).app U (F.insert _ [p]) (F.insert _ L) :=
  (F.glue_insert_left (refl A) (.cons (p.isImage_self (outgoing_refl_comp A.1)) .nil) L h).symm

/-- The vacuum of an identity bordism is the unit. -/
theorem insert_nil (A : LineObject.ToPoint S) (U : Opens S.space) :
    F.insert (refl A) [] = (T.obj (refl A)).restrict le_top (T.one A) (U := U) := by
  have h : (T.obj (refl A)).HasBasesOf U fun N _ x =>
      (T.glue (.reflLeft (refl A))).app N x (F.insert (refl A) []) = x :=
    F.hasBasesOf (refl A) fun N _ L hL => by
      have e : L ++ [] = L := List.append_nil L
      exact (F.glue_insert_right (refl A) L .nil (e.symm ▸ hL)).trans (congrArg _ e)
  refine (T.obj (refl A)).ext_near fun s hs => ?_
  obtain ⟨N, hN, ι, _, e, a, hs, he, hx⟩ :=
    h.exists_eq_sum ((T.obj (refl A)).restrict le_top (T.one A)) hs
  refine ⟨N, hN, hs, (F.restrict_insert _ hN []).trans ?_⟩
  have k := T.one_glue (.reflRight (refl A)) rfl N (F.insert (refl A) [])
  rw [(T.obj (refl A)).restrict_restrict] at hx
  rw [hx, ← reflLeft_refl] at k
  rw [(T.obj (refl A)).restrict_restrict, hx]
  refine k.symm.trans ?_
  simp only [map_sum, LinearMap.sum_apply, ((T.glue _).app_smul_left), he]

/-- Near every parameter the square of the insertion of a moving frame is a number. -/
theorem exists_glue_self (p : (refl A).MovingFrame n.natAbs U) (hs : s ∈ U) :
    ∃ (N : Opens S.space) (_ : N ≤ U) (c : ℤ), s ∈ N ∧ ∀ {T : LineTwist 𝓘(ℝ, PUnit.{1}) PUnit.{1}}
      (F : FreeFermions n T) {N' : Opens S.space} (h : N' ≤ U), N' ≤ N →
        (T.glue (.reflRight (refl A))).app N' (F.insert _ [p.restrict h])
          (F.insert _ [p.restrict h]) = c • F.insert (refl A) [] := by
  let y (t : U) : range A.1.incl := ⟨(p.2.1 t).point.1, (core_refl A.1).subset (p.2.1 t).point.2⟩
  have hy : Continuous y :=
    (continuous_subtype_val.comp (Frame.continuous_point.comp p.2.1.continuous)).subtype_mk _
  have h := ((IsLocallyConstant.iff_continuous _).2
    (A.1.continuous_direction.comp hy)).eventually_eq ⟨s, hs⟩
  have h : ∀ᶠ t in 𝓝 s, ∀ ht : t ∈ U, A.1.direction (y ⟨t, ht⟩) = A.1.direction (y ⟨s, hs⟩) :=
    (congrArg (Filter.Eventually _) (U.isOpenEmbedding'.map_nhds_eq ⟨s, hs⟩)).mp
      (h.mono fun t e _ => e)
  have h' := exists_opens h
  obtain ⟨W, hW, h'⟩ := h'
  refine ⟨U ⊓ W, inf_le_left, -(n.sign * A.1.direction (y ⟨s, hs⟩)), ⟨hs, hW⟩, fun F N' h₁ h₂ => ?_⟩
  refine F.glue_insert_self A (.reflRight (refl A)) rfl (p.restrict h₁) _ fun t => ?_
  rw [← h' t (h₂ t.2).2 (h₁ t.2)]
  exact LineObject.eventually_isSquare (p.2.1 ⟨t, h₁ t.2⟩).2.1.2 (y := y ⟨t, h₁ t.2⟩)
    (p.2.1 ⟨t, h₁ t.2⟩).2.2.2

theorem glue_glue_self_right {c : ℤ} {a : (T.obj (refl A₀)).sections U}
    (h : (T.glue (.reflRight (refl A₀))).app U a a = c • F.insert (refl A₀) [])
    (x : (T.obj B).sections U) :
    (T.glue (.reflLeft B)).app U ((T.glue (.reflLeft B)).app U x a) a = c • x := by
  rw [T.glue_reflLeft_assoc, h, map_zsmul, F.insert_nil, T.glue_one (.reflLeft B) rfl]

theorem glue_glue_self_left {c : ℤ} {a : (T.obj (refl A₁)).sections U}
    (h : (T.glue (.reflRight (refl A₁))).app U a a = c • F.insert (refl A₁) [])
    (x : (T.obj B).sections U) :
    (T.glue (.reflRight B)).app U a ((T.glue (.reflRight B)).app U a x) = c • x := by
  rw [T.glue_reflRight_assoc, h, map_zsmul, LinearMap.smul_apply, F.insert_nil,
    T.one_glue (.reflRight B) rfl]

end FreeFermions

end Supermanifold

end
