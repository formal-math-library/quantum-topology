import Canon.Lemmas.Supergeometry.Line.CliffordTwist
import Canon.Lemmas.Supergeometry.Line.FermionFock

/-!
# Insertions in the twist of Fock spaces

## Main definitions

* `Supermanifold.LineBordism.MovingFrame.insertion L`: the vacuum with spinors inserted at moving
  points.

## Main results

* `Supermanifold.isConstant_flatCliffordTwist`: the twist of degree zero is constant.
-/

open TopologicalSpace Set Filter Topology Module FurtherTheory
open scoped Manifold TensorProduct

noncomputable section

theorem FurtherTheory.eventually_isNear_of_continuous {X S : Type*} [TopologicalSpace X]
    [TopologicalSpace S] [T2Space X] {p : X → S} (h : IsFibrewiseConnected p) (hp : IsProperMap p)
    {U : Opens S} {a : U → X} (ha : Continuous a) (hpa : ∀ s, p (a s) = s.1) (s : U) :
    ∀ᶠ t in 𝓝 s, IsNear (fibreComponent (a s) (hpa s)) (fibreComponent (a t) (hpa t)) := by
  obtain ⟨n, hn⟩ := h.exists_classify hp s.1
  have hs := hn.self_of_nhds
  filter_upwards [continuous_subtype_val.continuousAt.eventually hn,
    ha.continuousAt.eventually (hs.1 (a s) (hpa s))] with t ht e
  exact (hs.isNear_iff ht).2 e.symm

section

variable {V W ι : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  (e : V ≃ₗ[ℝ] W) {v : ι → V} {w : ι → W}

include e in
theorem sum_smul_eq_zero [Fintype ι] {c : ι → ℝ} (h : ∀ i, e (v i) = w i)
    (h₀ : ∑ i, c i • w i = 0) : ∑ i, c i • v i = 0 :=
  e.injective (by simp only [map_sum, map_smul, h, h₀, map_zero])

include e in
theorem exists_basis (h : ∀ i, e (v i) = w i) (hb : ∃ b : Basis ι ℝ W, ∀ i, b i = w i) :
    ∃ b : Basis ι ℝ V, ∀ i, b i = v i := by
  obtain ⟨b, hb⟩ := hb
  exact ⟨b.map e.symm, fun i => by rw [b.map_apply, hb, ← h, e.symm_apply_apply]⟩

end

namespace Supermanifold

open LineFamily LineBordism

namespace LineBordism.MovingFrame

variable {S S' : Supermanifold.{0}} {Y₀ Y₁ : LineObject S} {B : LineBordism Y₀ Y₁} {n : ℤ}
  {U V : Opens S.space}

theorem eventually_isNear (p : B.MovingFrame n.natAbs U) (s : U) :
    ∀ᶠ t in 𝓝 s, IsNear (p.component s) (p.component t) :=
  eventually_isNear_of_continuous (p := B.family.spinProj B.core)
    (Spin.isFibrewiseConnected B.isFibrewiseConnected) (Spin.isProperMap_proj B.isProperMap_core)
    (Frame.continuous_toSpin.comp p.2.1.continuous) (fun t => Frame.proj_toSpin (p.2.2 t)) s

theorem isFlat_wedge (L : List (B.MovingFrame n.natAbs U)) : (B.fockSystem n).IsFlat (wedge L) := by
  intro s
  have h : ∀ᶠ t in 𝓝 s, ∀ p ∈ L, IsNear (p.component s) (p.component t) :=
    (eventually_all_finite L.finite_toSet).2 fun p _ => p.eventually_isNear s
  rw [← U.isOpenEmbedding'.map_nhds_eq s, eventually_map]
  filter_upwards [h, continuous_subtype_val.continuousAt.eventually
    (B.eventually_exists_isTransport s.1)] with t ht ⟨φ, hφ⟩ _
  refine (LinearMap.congr_fun (hφ.transport_eq n) _).trans ((Fock.Iso.map_mk _ _).trans
    (congrArg _ ((Fock.push_wedge _ _ L).trans (Fock.wedge_congr ?_))))
  exact List.forall₂_same.2 fun p hp => congrArg (Sigma.mk p.1) ((hφ.piece _ _).1 (ht p hp))

theorem wedge_map_restrict (h : U ≤ V) (L : List (B.MovingFrame n.natAbs V)) (s : U) :
    wedge (L.map (.restrict h)) s = wedge L (Set.inclusion h s) :=
  congrArg _ (Fock.wedge_map _ _ L)

/-- The vacuum with spinors inserted at moving points, in the twist of the Fock spaces. -/
def insertion (L : List (B.MovingFrame n.natAbs U)) : (B.fockSystem n).sheaf.sections U :=
  (isFlat_wedge L).toSection

theorem sum_insertion {ι : Type} [Fintype ι] (c : ι → ℝ) (L : ι → List (B.MovingFrame n.natAbs U))
    (h : ∀ s, ∑ i, c i • product (L i) s = 0) : ∑ i, c i • insertion (L i) = 0 := by
  refine Subtype.ext (funext fun s => (map_sum ((B.fockSystem n).value s) _ _).trans ?_)
  have e := sum_smul_eq_zero (V := (B.fockSystem n).fibre s.1) (B.fockEquiv n s.1)
    (fun i => fockEquiv_wedge (L i) s) (h s)
  refine Eq.trans ?_ ((congrArg (1 ⊗ₜ ·) e).trans (TensorProduct.tmul_zero _ _))
  exact (Finset.sum_congr rfl fun i _ => (TensorProduct.tmul_smul _ _ _).symm).trans
    (TensorProduct.tmul_sum _ _ _).symm

theorem isBasis_insertion {ι : Type} [Fintype ι] (L : ι → List (B.MovingFrame n.natAbs U))
    (h : ∀ s, ∃ b : Basis ι ℝ (B.FockSpace n.natAbs s.1), ∀ i, b i = product (L i) s) :
    (B.fockSystem n).sheaf.IsBasis fun i => insertion (L i) :=
  (B.fockSystem n).locallyFree.isBasis fun _ h' => LocalSystem.bijective_linearCombination
    (fun i => isFlat_wedge (L i)) (fun t => exists_basis (B.fockEquiv n t.1)
      (fun i => fockEquiv_wedge (L i) t) (h t)) h'

end LineBordism.MovingFrame

section

variable {S S' : Supermanifold.{0}} {f : Hom S' S} {n : ℤ}

open MovingFrame

theorem LineBordism.MovingFrame.IsImage.map_piece {Y₀' Y₁' : LineObject S'} {Y₀ Y₁ : LineObject S}
    {B' : LineBordism Y₀' Y₁'} {B : LineBordism Y₀ Y₁} {φ : Germ B'.core B.core}
    (hφ : IsIsometricGerm f B'.family B.family φ) {U' : Opens S'.space} {U : Opens S.space}
    {p' : B'.MovingFrame n.natAbs U'} {p : B.MovingFrame n.natAbs U} (h : IsImage f φ p' p) (t : U')
    (ht : f t.1 ∈ U) :
    (⟨p'.1, spinMap hφ t.1 (p'.component t)⟩ : B.Pieces n (f t.1)) = p.piece ⟨f t.1, ht⟩ := by
  obtain ⟨i, a, ha⟩ := p'
  obtain ⟨j, b, hb⟩ := p
  obtain ⟨rfl, h⟩ := h
  exact congrArg (Sigma.mk i) (congrArg ConnectedComponents.mk
    (Subtype.ext ((Frame.isImage_iff hφ).1 (h t ⟨f t.1, ht⟩ rfl))))

theorem LineBordism.Map.IsFibrewise.fock_wedge {Y₀' Y₁' : LineObject S'} {Y₀ Y₁ : LineObject S}
    {B' : LineBordism Y₀' Y₁'} {B : LineBordism Y₀ Y₁} {φ : LineBordism.Map f B' B}
    (h : φ.IsFibrewise) {U' : Opens S'.space} {U : Opens S.space}
    {L' : List (B'.MovingFrame n.natAbs U')} {L : List (B.MovingFrame n.natAbs U)}
    (hL : List.Forall₂ (IsImage f φ.onFamily) L' L) (t : U') (ht : f t.1 ∈ U) :
    h.fock n t.1 (wedge L ⟨f t.1, ht⟩) = wedge L' t := by
  refine Fock.Iso.symm_map_eq ((Fock.Iso.map_mk _ _).trans (congrArg _
    ((Fock.push_wedge _ _ L').trans (Fock.wedge_congr (hL.imp fun p' p hp => ?_)))))
  exact hp.map_piece φ.isIsometric t ht

theorem LineBordism.Map.IsUnion.fock_wedge {Y₀ Y₁ Z₀ Z₁ W₀ W₁ : LineObject S}
    {B : LineBordism Y₀ Y₁} {C : LineBordism Z₀ Z₁} {D : LineBordism W₀ W₁}
    {φ : LineBordism.Map (.id S) B D} {ψ : LineBordism.Map (.id S) C D} (w : φ.IsUnion ψ)
    {U : Opens S.space} {L : List (B.MovingFrame n.natAbs U)} {L' : List (C.MovingFrame n.natAbs U)}
    {M M' : List (D.MovingFrame n.natAbs U)} (h : List.Forall₂ (IsImage (.id S) φ.onFamily) L M)
    (h' : List.Forall₂ (IsImage (.id S) ψ.onFamily) L' M') (s : U) :
    w.fock n s.1 (wedge L s) (wedge L' s) = wedge (M ++ M') s := by
  refine (Fock.Iso.union_toSpace _ _ _).trans (congrArg _ ?_)
  rw [Fock.wedge_append]
  refine congrArg₂ (· * ·)
    ((Fock.push_wedge _ _ L).trans (Fock.wedge_congr (h.imp fun _ _ e => ?_)))
    ((Fock.push_wedge _ _ L').trans (Fock.wedge_congr (h'.imp fun _ _ e => ?_)))
  · exact e.map_piece φ.isIsometric s s.2
  · exact e.map_piece ψ.isIsometric s s.2

theorem LineBordism.MovingFrame.pairwise_piece {Y₀ Y₁ : LineObject S} {B : LineBordism Y₀ Y₁}
    {U : Opens S.space} {L : List (B.MovingFrame n.natAbs U)} {s : U}
    (hL : LinearIndependent ℝ fun i => (L.get i).coeff s) :
    (L.map (·.piece s)).Pairwise fun x y => x ≠ y ∧ x ≠ -y := by
  rw [List.pairwise_map, List.pairwise_iff_get]
  intro i j hij
  have key := hL.notMem_span_image (s := {j}) (x := i) (by simpa using hij.ne)
  have hj : (L.get j).coeff s ∈ Submodule.span ℝ ((fun i => (L.get i).coeff s) '' {j}) :=
    Submodule.subset_span ⟨j, rfl, rfl⟩
  refine ⟨fun e => key ?_, fun e => key ?_⟩
  · rw [← chainEquiv_piece, e, chainEquiv_piece]
    exact hj
  · rw [← chainEquiv_piece, e, Fock.Chain.of_neg, map_neg, chainEquiv_piece]
    exact neg_mem hj

theorem LineBordism.IsGluing.fock_wedge {Y₀ Y₁ Y₂ : LineObject S} {B₁ : LineBordism Y₀ Y₁}
    {B₂ : LineBordism Y₁ Y₂} {B : LineBordism Y₀ Y₂} {g₁ : Germ B₁.core B.core}
    {g₂ : Germ B₂.core B.core} (h : IsGluing g₁ g₂) {U : Opens S.space}
    {L₂ : List (B₂.MovingFrame n.natAbs U)} {L₁ : List (B₁.MovingFrame n.natAbs U)}
    {M₂ M₁ : List (B.MovingFrame n.natAbs U)} (h₂ : List.Forall₂ (IsImage (.id S) g₂) L₂ M₂)
    (h₁ : List.Forall₂ (IsImage (.id S) g₁) L₁ M₁) {s : U}
    (hL : LinearIndependent ℝ fun i => ((M₂ ++ M₁).get i).coeff s) :
    h.fock n s.1 (wedge L₂ s) (wedge L₁ s) = wedge (M₂ ++ M₁) s := by
  have key {ι κ X : Type} {x : ι → X} {y : κ → X} {L : List ι} {M : List κ}
      (h : List.Forall₂ (fun i j => x i = y j) L M) : L.map x = M.map y :=
    List.forall₂_eq_eq_eq ▸ List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 h)
  refine (((h.pieces s.1).copies n).glue_wedge ?_ (pairwise_piece hL)).trans
    (congrArg _ (Fock.wedge_map _ _ _))
  rw [List.map_append]
  exact congrArg₂ (· ++ ·) (key (h₂.imp fun _ _ e => e.map_piece h.1.2 s s.2))
    (key (h₁.imp fun _ _ e => e.map_piece h.1.1 s s.2))

end

section

variable {S : Supermanifold.{0}} {Y : LineObject S} {n : ℤ} {U : Opens S.space}

/-- A function that is a square has values that are not negative. -/
theorem nonneg_time_of_isSquare {M : Supermanifold.{0}} {c : LineChart M} {W : Opens M.space}
    (h : W ≤ c.domain) {x : M.space} (hx : x ∈ W) {ε : ℤˣ}
    (hε : IsSquare ((ε : ℤ) • M.restrict h c.coords.time)) : 0 ≤ (ε : ℤ) * c.time x := by
  obtain ⟨b, hb⟩ := hε
  have e := congrArg (M.evalAt ⟨x, hx⟩) hb
  rw [map_zsmul, M.evalAt_restrict, map_mul, zsmul_eq_mul] at e
  rw [LineChart.time, dif_pos (h hx), e]
  exact mul_self_nonneg _

/-- The direction of the time on the positive side is determined by the sign of the time there. -/
theorem LineObject.direction_eq_of_imp {c : LineChart Y.total} (hc : c ∈ Y.atlas)
    {y : range Y.incl} (hy : y.1 ∈ c.domain) {ε : ℤˣ}
    (h : ∀ᶠ x in 𝓝 y.1, x ∈ Y.plus → ∃ (W : Opens Y.total.space) (h : W ≤ c.domain), x ∈ W ∧
      IsSquare ((ε : ℤ) • Y.total.restrict h c.coords.time)) : Y.direction y = ε := by
  obtain ⟨x, hx, h₁, h₂⟩ := ((mem_closure_iff_frequently.1
    (Y.core_subset_closure y.2).1).and_eventually
      ((Y.eventually_mem_side_iff hc y hy).and h)).exists
  obtain ⟨W, hW, hxW, h₂⟩ := h₂ hx
  replace h₁ := h₁.1.1 hx
  replace h₂ := nonneg_time_of_isSquare hW hxW h₂
  rcases Int.units_eq_one_or (Y.direction y) with e | e <;> rw [e] at h₁ ⊢ <;>
    rcases Int.units_eq_one_or ε with rfl | rfl <;> first | rfl | (simp at h₁ h₂; linarith)

/-- The points of the spin double cover of an object differ from their negatives. -/
theorem LineObject.points_ne_neg {s : S.space} (q : (Y.points s).Point) : q ≠ -q := by
  obtain ⟨a, ha, rfl⟩ := exists_fibreComponent_eq (q : Y.SpinComponents (range Y.incl) s)
  intro e
  have h₁ := (Y.refl.exists_other_spinEnd (.inr ⟨a, ha⟩)).1 (.inr ⟨-a, ha⟩)
    (congrArg (spinMap Y.refl.isIsometric_outgoing s) e.symm)
  rcases h₁ with h₁ | h₁
  · exact Spin.neg_ne_self a (congrArg Subtype.val (Sum.inr_injective h₁))
  · exact units_ne_neg_self _ h₁

theorem LineBordism.MovingFrame.exists_target_eq (p : Y.refl.MovingFrame n.natAbs U) (s : U) :
    ∃ (a : Y.Spin (range Y.incl)) (ha : Y.proj a.point = s.1), a.point.1 = (p.2.1 s).point.1 ∧
      (((Y.refl.pieces s.1).copies n).target
        ⟨p.1, (fibreComponent a ha : Y.SpinComponents (range Y.incl) s)⟩) = p.piece s := by
  obtain ⟨y, hy⟩ := surjective_outgoing_refl Y (p.2.1 s).toSpin.point
  obtain ⟨a, rfl, h⟩ := Spin.exists_map_eq Y.refl.isIsometric_outgoing hy.symm
  have hy := congrArg Subtype.val (hy.trans (p.2.1 s).point_toSpin)
  refine ⟨a, (congrArg Y.proj hy).trans (p.2.2 s), hy, congrArg (Sigma.mk p.1) ?_⟩
  exact congrArg ConnectedComponents.mk (Subtype.ext h)

theorem LineBordism.IsGluing.fock_self {g₁ g₂ : Germ Y.refl.core Y.refl.core} (h : IsGluing g₁ g₂)
    (e : g₁ = .id _) (p : Y.refl.MovingFrame n.natAbs U) {ε : ℤˣ} {s : U}
    (hε : ∀ᶠ x in 𝓝 (p.2.1 s).point.1, x ∈ Y.plus → ∃ (W : Opens Y.total.space)
      (h : W ≤ (p.2.1 s).2.1.1.domain), x ∈ W ∧
        IsSquare ((ε : ℤ) • Y.total.restrict h (p.2.1 s).2.1.1.coords.time)) :
    h.fock n s.1 (MovingFrame.wedge [p] s) (MovingFrame.wedge [p] s) =
      -(n.sign * ε : ℤ) • fockOne n Y s.1 := by
  obtain ⟨a, ha, ha', hp⟩ := p.exists_target_eq s
  have hy : a.point.1 ∈ (p.2.1 s).2.1.1.domain := ha' ▸ (p.2.1 s).2.2.2
  rw [← ha'] at hε
  have h₁ := ((h.pieces s.1).copies n).glue_self (q := ⟨p.1, (fibreComponent a ha :
    Y.SpinComponents (range Y.incl) s)⟩) ?_ ?_
  · have h₂ : MovingFrame.wedge [p] s = Fock.Pieces.toSpace _ (ExteriorAlgebra.ι ℝ (.of
      (((Y.refl.pieces s.1).copies n).target ⟨p.1, (fibreComponent a ha :
        Y.SpinComponents (range Y.incl) s)⟩))) := by
      rw [hp]
      exact congrArg (Fock.Pieces.toSpace _) (mul_one _)
    have h₃ : -((Y.points s.1).copies n).sign ⟨p.1, (fibreComponent a ha :
        Y.SpinComponents (range Y.incl) s)⟩ = (-(n.sign * ε : ℤ) : ℤ) := by
      rw [← LineObject.direction_eq_of_imp (p.2.1 s).2.1.2 hy hε, Int.cast_neg, Int.cast_mul]
      rfl
    rw [h₂]
    exact h₁.trans ((congrArg (· • _) h₃).trans (Int.cast_smul_eq_zsmul ℝ _ _))
  · rintro ⟨i, x⟩
    exact congrArg (Sigma.mk i) (spinMap_id _ e s.1 x)
  · intro e
    exact LineObject.points_ne_neg _ (eq_of_heq (Sigma.mk.inj e).2)

end

open MovingFrame LineBordism.Over

variable {S S' : Supermanifold.{0}} {f : Hom S' S} {A₀ A₁ A₂ C₀ C₁ D₀ D₁ : LineObject.ToPoint S}
  {A₀' A₁' : LineObject.ToPoint S'} {n : ℤ} {U : Opens S.space} {U' : Opens S'.space}

/-- Maps of bordisms carry insertions to insertions. -/
theorem map_insertion {B' : LineBordism.Over A₀' A₁'} {B : LineBordism.Over A₀ A₁} (φ : Map f B' B)
    (hU : U' ≤ Opens.comap f.toContinuousMap U) {L' : List (B'.MovingFrame n.natAbs U')}
    {L : List (B.MovingFrame n.natAbs U)} (h : List.Forall₂ (IsImage f φ.onFamily) L' L) :
    (B'.fockSystem n).sheaf.restrict hU (((flatCliffordTwist n).map φ.toMap
      φ.isFibrewise).onSections.app U (insertion L)) = insertion L' :=
  (congrArg ((B'.fockSystem n).sheaf.restrict hU) (LocalSystem.Map.pullback_toSection _ _)).trans
    (Subtype.ext (funext fun t => congrArg (1 ⊗ₜ ·) (φ.isFibrewise.fock_wedge h t (hU t.2))))

theorem union_insertion {B : LineBordism.Over A₀ A₁} {C : LineBordism.Over C₀ C₁}
    {D : LineBordism.Over D₀ D₁} (w : Union B C D) {L : List (B.MovingFrame n.natAbs U)}
    {L' : List (C.MovingFrame n.natAbs U)} {M M' : List (D.MovingFrame n.natAbs U)}
    (h : List.Forall₂ (IsImage (.id S) w.left.onFamily) L M)
    (h' : List.Forall₂ (IsImage (.id S) w.right.onFamily) L' M') :
    ((flatCliffordTwist n).union w.isUnion).onSections.app U (insertion L) (insertion L') =
      insertion (M ++ M') :=
  (LocalSystem.Product.mul_toSection _ _ _).trans
    (Subtype.ext (funext fun s => congrArg (1 ⊗ₜ ·) (w.isUnion.fock_wedge h h' s)))

theorem glue_insertion {B₁ : LineBordism.Over A₀ A₁} {B₂ : LineBordism.Over A₁ A₂}
    {B : LineBordism.Over A₀ A₂} (g : Gluing B₁ B₂ B) {L₂ : List (B₂.MovingFrame n.natAbs U)}
    {L₁ : List (B₁.MovingFrame n.natAbs U)} {M₂ M₁ : List (B.MovingFrame n.natAbs U)}
    (h₂ : List.Forall₂ (IsImage (.id S) g.second) L₂ M₂)
    (h₁ : List.Forall₂ (IsImage (.id S) g.first) L₁ M₁)
    (h : ∀ s : U, LinearIndependent ℝ fun i => ((M₂ ++ M₁).get i).coeff s) :
    ((flatCliffordTwist n).glue g.isGluing).onSections.app U (insertion L₂) (insertion L₁) =
      insertion (M₂ ++ M₁) :=
  (LocalSystem.Product.mul_toSection _ _ _).trans
    (Subtype.ext (funext fun s => congrArg (1 ⊗ₜ ·) (g.isGluing.fock_wedge h₂ h₁ (h s))))

/-- The twist of the Fock spaces of no copies of a bordism is constant. -/
theorem isConstant_flatCliffordTwist :
    FermionicPowers.IsConstant ((flatCliffordTwist 0).toLineTwist 𝓘(ℝ, PUnit.{1}) PUnit) := by
  have hmap {S' S : Supermanifold.{0}} {f : Hom S' S} {A₀' A₁' : LineObject.ToPoint S'}
      {A₀ A₁ : LineObject.ToPoint S} {B' : LineBordism.Over A₀' A₁'} {B : LineBordism.Over A₀ A₁}
      (φ : Map f B' B) : (((flatCliffordTwist 0).toLineTwist 𝓘(ℝ, PUnit.{1}) PUnit).map φ).app ⊤
        (insertion (n := 0) (B := B.toLineBordism) []) = insertion (B := B'.toLineBordism) [] :=
    (ModuleSheaf.restrict_refl _ _ _).symm.trans (map_insertion φ le_rfl .nil)
  refine ⟨fun B => insertion (n := 0) (B := B.toLineBordism) [], fun B => ⟨?_, ?_⟩, hmap,
    fun g => glue_insertion g .nil .nil fun s => ?_, fun w => union_insertion w .nil .nil⟩
  · exact (LineTwist.map_flip _ B.flip rfl ⊤ _).symm.trans ((hmap B.flip).trans (one_smul ℤ _).symm)
  · refine LocalSystem.isFreeOn_toSection (isFlat_wedge (n := 0) (B := B.toLineBordism) []) fun s => ?_
    have : IsEmpty ((B.pieces s.1).copies 0).pieces.Piece := ⟨fun x => x.1.elim0⟩
    exact Fock.Pieces.existsUnique_smul_one _
  · exact linearIndependent_empty_type (ι := Fin 0)

end Supermanifold

end
