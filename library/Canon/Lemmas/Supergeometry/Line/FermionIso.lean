import Canon.Lemmas.Supergeometry.Line.FermionLaws
import Canon.Lemmas.Supergeometry.TensorFrames

/-!
# Uniqueness of the Clifford twist

Two Clifford twists of the same degree are isomorphic, by the only operators that send insertions to
insertions.

## Main definitions

* `Supermanifold.FreeFermions.comparison F F' B`: the isomorphism for a bordism `B`.

## Main results

* `Supermanifold.FreeFermions.comparison_map`, `Supermanifold.FreeFermions.comparison_glue`,
  `Supermanifold.FreeFermions.comparison_one`, `Supermanifold.FreeFermions.comparison_union`:
  it commutes with the pullbacks and the multiplications.
-/

open TopologicalSpace Module
open scoped Manifold

noncomputable section

namespace Supermanifold.FreeFermions

open LineFamily LineBordism LineBordism.Over MovingFrame ModuleSheaf

variable {n : ℤ} {T T' : LineTwist 𝓘(ℝ, PUnit.{1}) PUnit.{1}} (F : FreeFermions n T)
  (F' : FreeFermions n T') {S : Supermanifold.{0}} {A₀ A₁ A₂ : LineObject.ToPoint S}
  (B : LineBordism.Over A₀ A₁) {U N : Opens S.space}

/-- A linear map that sends a basis of insertions to insertions sends all insertions to
insertions. -/
theorem lift_insert {ι : Type} [Fintype ι] {L : ι → List (B.MovingFrame n.natAbs N)}
    (hb : ∀ t : N, ∃ b : Basis ι ℝ (B.Fock n t.1), ∀ i, b i = wedge (L i) t) (h : U ≤ N)
    (L' : List (B.MovingFrame n.natAbs U)) :
    (F.isBasis_of_wedge B hb).lift (fun i => F'.insert B (L i)) h (F.insert B L') =
      F'.insert B L' := by
  refine (T'.obj B).ext_near fun s hs => ?_
  have h' := exists_eventually_eq_sum (L := fun i => (L i).map (.restrict h)) (s := ⟨s, hs⟩)
    (exists_basis_restrict h ⟨s, hs⟩ (hb ⟨s, h hs⟩)) L'
  obtain ⟨c, h'⟩ := h'
  have h' := exists_opens h'
  obtain ⟨W, hW, h'⟩ := h'
  have h' (t : (U ⊓ W : Opens S.space)) : wedge (L'.map (.restrict inf_le_left)) t =
      ∑ i, c i • wedge ((L i).map (.restrict (inf_le_left.trans h))) t := by
    simpa only [wedge_map_restrict] using h' t.1 t.2.2 t.2.1
  refine ⟨U ⊓ W, inf_le_left, ⟨hs, hW⟩, ?_⟩
  rw [← IsBasis.lift_restrict, F.restrict_insert, F'.restrict_insert, F.insert_eq_sum B h',
    F'.insert_eq_sum B h', map_sum]
  refine Finset.sum_congr rfl fun i _ => (LinearMap.map_smul_of_tower _ _ _).trans
    (congrArg (c i • ·) ?_)
  rw [← F.restrict_insert, ← F'.restrict_insert, IsBasis.lift_apply]

/-- There is exactly one operator between two Clifford twists of the same degree that sends
insertions to insertions. -/
theorem existsUnique_operator : ∃! θ : Operator (T.obj B) (T'.obj B),
    ∀ (U : Opens S.space) (L : List (B.MovingFrame n.natAbs U)),
      θ.app U (F.insert B L) = F'.insert B L := by
  have key := existsUnique_operator_of_frames (V := T.obj B) (W := T'.obj B)
    (fun U x y => ∃ L : List (B.MovingFrame n.natAbs U), F.insert B L = x ∧ F'.insert B L = y)
    ?_ ?_ fun s => ?_
  · obtain ⟨θ, h, hu⟩ := key
    refine ⟨θ, fun U L => h U _ _ ⟨L, rfl, rfl⟩, fun θ' h' => hu θ' ?_⟩
    rintro U _ _ ⟨L, rfl, rfl⟩
    exact h' U L
  · rintro U U' h _ _ ⟨L, rfl, rfl⟩
    exact ⟨_, (F.restrict_insert B h L).symm, (F'.restrict_insert B h L).symm⟩
  · rintro U _ _ ⟨L, rfl, rfl⟩
    exact ⟨_, (F.parity_insert B L).symm, (F'.parity_insert B L).symm⟩
  · have h := exists_basis_near (U := ⊤) (s := s) B.toLineBordism n trivial
    obtain ⟨N, -, ι, _, L, hs, hb⟩ := h
    refine ⟨N, ι, _, _, fun i => F'.insert B (L i), hs, F.isBasis_of_wedge B hb,
      fun i => ⟨L i, rfl, rfl⟩, ?_⟩
    rintro U h a _ ⟨L', hL', rfl⟩
    rw [← F.lift_insert F' B hb h, hL', IsBasis.lift_sum]

/-- The operator between two Clifford twists of the same degree that sends insertions to
insertions. -/
def comparison : Operator (T.obj B) (T'.obj B) :=
  (F.existsUnique_operator F' B).choose

theorem comparison_insert (L : List (B.MovingFrame n.natAbs U)) :
    (F.comparison F' B).app U (F.insert B L) = F'.insert B L :=
  (F.existsUnique_operator F' B).choose_spec.1 U L

theorem comparison_comparison (x : (T.obj B).sections U) :
    (F'.comparison F B).app U ((F.comparison F' B).app U x) = x := by
  have h : (F'.comparison F B).comp (F.comparison F' B) = .id _ :=
    (F.existsUnique_operator F B).unique (fun U L =>
      (congrArg _ (F.comparison_insert F' B L)).trans (F'.comparison_insert F B L)) fun _ _ => rfl
  exact congrArg (fun θ : Operator _ _ => θ.app U x) h

theorem isHomeomorph_comparison (U : Opens S.space) : IsHomeomorph ((F.comparison F' B).app U) :=
  (Homeomorph.mk ⟨(F.comparison F' B).app U, (F'.comparison F B).app U,
    F.comparison_comparison F' B, F'.comparison_comparison F B⟩ ((F.comparison F' B).continuous U)
      ((F'.comparison F B).continuous U)).isHomeomorph

variable {B}

theorem comparison_map {S' : Supermanifold.{0}} {f : Hom S' S} {A₀' A₁' : LineObject.ToPoint S'}
    {B' : LineBordism.Over A₀' A₁'} (φ : Map f B' B) (x : (T.obj B).sections U) :
    (F.comparison F' B').app _ ((T.map φ).app U x) =
      (T'.map φ).app U ((F.comparison F' B).app U x) :=
  Cohomomorphism.app_app_of_bases (F.hasBasesOf B fun N hN L _ =>
    (T'.obj B').ext_near fun t ht => by
      obtain ⟨N', hN', L', ht, hL⟩ := φ.isFibrewise.exists_forall₂_isImage L ht
      refine ⟨N', hN', ht, ?_⟩
      rw [← (F.comparison F' B').natural, F.map_insert φ hN' L' L hL, F.comparison_insert,
        F.comparison_insert, F'.map_insert φ hN' L' L hL]) x

theorem hasDegree_comparison (L : List (B.MovingFrame n.natAbs U)) :
    (T'.obj B).HasDegree ((F.comparison F' B).app U (F.insert B L)) L.length :=
  F.comparison_insert F' B L ▸ F'.hasDegree_insert B L

theorem comparison_union {C₀ C₁ D₀ D₁ : LineObject.ToPoint S} {C : LineBordism.Over C₀ C₁}
    {D : LineBordism.Over D₀ D₁} (w : Union B C D) (x : (T.obj B).sections U)
    (y : (T.obj C).sections U) : (F.comparison F' D).app U ((T.union w).app U x y) =
      (T'.union w).app U ((F.comparison F' B).app U x) ((F.comparison F' C).app U y) :=
  Bilinear.app_app_of_bases_left (F.hasBasesOf_isImage B w.left.isIsometric fun N hN L M hL _ =>
    Bilinear.app_app_of_bases_right (F.hasDegree_insert B L) (F.hasDegree_comparison F' L)
      (F.hasBasesOf_isImage C w.right.isIsometric fun N' h L' M' hL' _ => by
        have hL : List.Forall₂ (IsImage (.id S) w.left.onFamily) (L.map (.restrict h))
            (M.map (.restrict h)) := List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
          (hL.imp fun _ _ e => e.restrict_restrict h))
        rw [F.restrict_insert, F.comparison_insert, F.comparison_insert,
          F.union_insert w _ _ _ _ hL hL', F'.union_insert w _ _ _ _ hL hL',
          F.comparison_insert]) _) x

theorem comparison_one (A : LineObject.ToPoint S) :
    (F.comparison F' (refl A)).app ⊤ (T.one A) = T'.one A := by
  have h := F.comparison_insert F' (refl A) (U := ⊤) []
  rwa [F.insert_nil, F'.insert_nil, (T.obj _).restrict_refl, (T'.obj _).restrict_refl] at h

variable (B)

theorem comparison_glue_frame (x : (T.obj B).sections U) (p : (refl A₀).MovingFrame n.natAbs U) :
    (F.comparison F' B).app U ((T.glue (.reflLeft B)).app U x (F.insert _ [p])) =
      (T'.glue (.reflLeft B)).app U ((F.comparison F' B).app U x) (F'.insert _ [p]) := by
  rw [← F.comparison_insert F']
  refine Bilinear.app_app_of_bases_left (fun s hs => ?_) x
  obtain ⟨N, hN, c, hs, hc⟩ := exists_glue_self p hs
  obtain ⟨N₁, hN₁, q, hs, hq, hq'⟩ := B.exists_incoming (p.restrict hN) ⟨s, hs⟩
  have h := exists_basis_append q hs (hq' _)
  obtain ⟨N', hN', ι, _, K, M, hs, hM, hK, hb⟩ := h
  have h₁ : N' ≤ N := hN'.trans hN₁
  refine ⟨N', h₁.trans hN, ι, _, fun i => F.insert B (K i ++ M i), hs, F.isBasis_of_wedge B hb,
    fun i => ?_⟩
  beta_reduce
  rw [F.restrict_insert, F.comparison_insert, F.comparison_insert]
  have h {T : LineTwist 𝓘(ℝ, PUnit.{1}) PUnit.{1}} (F : FreeFermions n T) :=
    F.glue_insert_right B (K i) (M := [p.restrict (h₁.trans hN)])
      (.cons (hq.restrict_restrict hN') .nil) (hK i)
  rcases hM i with e | e
  · rw [e, List.append_nil]
    exact ((congrArg _ (h F)).trans (F.comparison_insert F' B _)).trans (h F').symm
  · rw [e]
    have k := (congrArg (fun x => (T.glue (.reflLeft B)).app N' x _) (h F)).symm.trans
      (F.glue_glue_self_right B (hc F (h₁.trans hN) h₁) (F.insert B (K i)))
    have k' := (congrArg (fun x => (T'.glue (.reflLeft B)).app N' x _) (h F')).symm.trans
      (F'.glue_glue_self_right B (hc F' (h₁.trans hN) h₁) (F'.insert B (K i)))
    exact (congrArg _ k).trans ((map_zsmul _ _ _).trans
      ((congrArg (c • ·) (F.comparison_insert F' B _)).trans k'.symm))

theorem comparison_frame_glue (p : (refl A₁).MovingFrame n.natAbs U) (x : (T.obj B).sections U) :
    (F.comparison F' B).app U ((T.glue (.reflRight B)).app U (F.insert _ [p]) x) =
      (T'.glue (.reflRight B)).app U (F'.insert _ [p]) ((F.comparison F' B).app U x) := by
  rw [← F.comparison_insert F']
  refine Bilinear.app_app_of_bases_right (F.hasDegree_insert (refl A₁) [p])
    (F.hasDegree_comparison F' [p]) (fun s hs => ?_) x
  obtain ⟨N, hN, c, hs, hc⟩ := exists_glue_self p hs
  obtain ⟨N₁, hN₁, q, hs, hq, hq'⟩ := B.exists_outgoing (p.restrict hN) ⟨s, hs⟩
  have h := exists_basis_append q hs (hq' _)
  obtain ⟨N', hN', ι, _, K, M, hs, hM, hK, hb⟩ := h
  have h₁ : N' ≤ N := hN'.trans hN₁
  refine ⟨N', h₁.trans hN, ι, _, fun i => F.insert B (K i ++ M i), hs, F.isBasis_of_wedge B hb,
    fun i => ?_⟩
  beta_reduce
  rw [F.restrict_insert, F.comparison_insert, F.comparison_insert]
  have h {T : LineTwist 𝓘(ℝ, PUnit.{1}) PUnit.{1}} (F : FreeFermions n T) :=
    F.glue_insert_left B (M := [p.restrict (h₁.trans hN)]) (.cons (hq.restrict_restrict hN') .nil)
      (K i) fun t => linearIndependent_perm List.perm_append_comm (hK i t)
  rcases hM i with e | e
  · rw [e, List.append_nil]
    exact ((congrArg _ (h F)).trans (F.comparison_insert F' B _)).trans (h F').symm
  · have k := (congrArg ((T.glue (.reflRight B)).app N' _) (h F)).symm.trans
      (F.glue_glue_self_left B (hc F (h₁.trans hN) h₁) (F.insert B (K i)))
    have k' := (congrArg ((T'.glue (.reflRight B)).app N' _) (h F')).symm.trans
      (F'.glue_glue_self_left B (hc F' (h₁.trans hN) h₁) (F'.insert B (K i)))
    rw [e, F.insert_append, F'.insert_append, map_smul, map_smul, map_smul]
    exact congrArg _ ((congrArg _ k).trans ((map_zsmul _ _ _).trans
      ((congrArg (c • ·) (F.comparison_insert F' B _)).trans k'.symm)))

theorem comparison_glue_insert (x : (T.obj B).sections U)
    {L : List ((refl A₀).MovingFrame n.natAbs U)}
    (h : ∀ s : U, LinearIndependent ℝ fun i => (L.get i).coeff s) :
    (F.comparison F' B).app U ((T.glue (.reflLeft B)).app U x (F.insert _ L)) =
      (T'.glue (.reflLeft B)).app U ((F.comparison F' B).app U x) (F'.insert _ L) := by
  induction L generalizing x with
  | nil => rw [F.insert_nil, F'.insert_nil, T.glue_one (.reflLeft B) rfl,
      T'.glue_one (.reflLeft B) rfl]
  | cons p L ih =>
    rw [F.insert_cons h, F'.insert_cons h, ← T.glue_reflLeft_assoc, ← T'.glue_reflLeft_assoc,
      ih _ fun s => (h s).comp Fin.succ (Fin.succ_injective _), comparison_glue_frame]

theorem comparison_insert_glue {L : List ((refl A₁).MovingFrame n.natAbs U)}
    (h : ∀ s : U, LinearIndependent ℝ fun i => (L.get i).coeff s) (x : (T.obj B).sections U) :
    (F.comparison F' B).app U ((T.glue (.reflRight B)).app U (F.insert _ L) x) =
      (T'.glue (.reflRight B)).app U (F'.insert _ L) ((F.comparison F' B).app U x) := by
  induction L with
  | nil => rw [F.insert_nil, F'.insert_nil, T.one_glue (.reflRight B) rfl,
      T'.one_glue (.reflRight B) rfl]
  | cons p L ih =>
    rw [F.insert_cons h, F'.insert_cons h, ← T.glue_reflRight_assoc, ← T'.glue_reflRight_assoc,
      comparison_frame_glue, ih fun s => (h s).comp Fin.succ (Fin.succ_injective _)]

theorem comparison_glue_reflLeft (x : (T.obj B).sections U) (a : (T.obj (refl A₀)).sections U) :
    (F.comparison F' B).app U ((T.glue (.reflLeft B)).app U x a) =
      (T'.glue (.reflLeft B)).app U ((F.comparison F' B).app U x)
        ((F.comparison F' (refl A₀)).app U a) :=
  Bilinear.app_app_of_bases_left (F.hasBasesOf B fun N hN L _ =>
    Bilinear.app_app_of_bases_right (F.hasDegree_insert B L) (F.hasDegree_comparison F' L)
      (F.hasBasesOf (refl A₀) fun N' h L' hL' => by
        rw [F.comparison_insert]
        exact F.comparison_glue_insert F' B _ hL') _) x

theorem comparison_glue_reflRight (a : (T.obj (refl A₁)).sections U) (x : (T.obj B).sections U) :
    (F.comparison F' B).app U ((T.glue (.reflRight B)).app U a x) =
      (T'.glue (.reflRight B)).app U ((F.comparison F' (refl A₁)).app U a)
        ((F.comparison F' B).app U x) :=
  Bilinear.app_app_of_bases_left (F.hasBasesOf (refl A₁) fun N hN L hL => by
    rw [F.comparison_insert]
    exact F.comparison_insert_glue F' B hL _) a

variable {B}

theorem comparison_glue {B₁ : LineBordism.Over A₀ A₁} {B₂ : LineBordism.Over A₁ A₂}
    {B : LineBordism.Over A₀ A₂} (g : Gluing B₁ B₂ B) (x : (T.obj B₂).sections U)
    (y : (T.obj B₁).sections U) : (F.comparison F' B).app U ((T.glue g).app U x y) =
      (T'.glue g).app U ((F.comparison F' B₂).app U x) ((F.comparison F' B₁).app U y) := by
  have h' := (T'.isTensorOver_glue g (.reflLeft B₂) (.reflRight B₁) rfl rfl).1
  obtain ⟨Λ, h, -⟩ := (T.isTensorOver_glue g (.reflLeft B₂) (.reflRight B₁) rfl rfl).2 _
    ((T'.glue g).precomp (F.comparison F' B₂) (F.comparison F' B₁))
      fun U x a y =>
        (congrArg (fun x => (T'.glue g).app U x _) (F.comparison_glue_reflLeft F' B₂ x a)).trans
          ((h' U _ _ _).trans (congrArg _ (F.comparison_glue_reflRight F' B₁ a y).symm))
  refine (Operator.app_eq_of_bases (fun s hs => ?_) _).trans (h U x y)
  have hb := g.isGluing.exists_basis n hs
  obtain ⟨N, hN, ι, _, L₂, L₁, M₂, M₁, hs, h₂, h₁, hb⟩ := hb
  refine ⟨N, hN, ι, _, _, hs, F.isBasis_of_wedge B hb,
    fun i => (F.comparison_insert F' B _).trans ?_⟩
  have hL t := linearIndependent_of_basis (hb t) i
  refine (F'.glue_insert g _ _ _ _ (h₂ i) (h₁ i) hL).symm.trans (Eq.trans ?_ ((h N _ _).symm.trans
    (congrArg _ (F.glue_insert g _ _ _ _ (h₂ i) (h₁ i) hL))))
  exact congrArg₂ ((T'.glue g).app N · ·) (F.comparison_insert F' B₂ _).symm
    (F.comparison_insert F' B₁ _).symm

end Supermanifold.FreeFermions

end
