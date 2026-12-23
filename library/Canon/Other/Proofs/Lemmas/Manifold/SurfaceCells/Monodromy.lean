import Canon.Other.Proofs.Lemmas.Manifold.SurfaceCells.Words
import Canon.Other.Proofs.Lemmas.Topology.LocalCocycle
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Loops in the core and the words of its corners

Reading off the cells that a loop in the core passes through gives its class in the group
presented by the corners, and the class is recovered by running along paths between the sites. So
a homotopy of the identity into the core makes the fundamental group a subgroup of that group.
-/

noncomputable section

open Set Filter Topology
open Path.Homotopic (Quotient)

namespace Canon.SurfaceCells

open Skein

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace SiteNet

variable (N : SiteNet V) [PathConnectedSpace N.S] (x₀ : N.S)

/-- The points of the surface in a cell. -/
def cellOn (a : Fin N.n) : Set N.S := Subtype.val ⁻¹' N.cell a

/-- The site of a cell, as a point of the surface. -/
def siteOn (a : Fin N.n) : N.S := ⟨N.site a, N.site_mem a⟩

open scoped Classical in
/-- The value of a path between two points inside a set, if there is one. -/
def valueIn (A : Set N.S) (y z : N.S) : FundamentalGroup N.S x₀ :=
  if h : JoinedIn A y z then pathValue (MonoidHom.id _) (Path.Homotopic.Quotient.mk h.somePath)
  else 1

variable {N x₀}

/-- Inside a simply connected set the value is the transport. -/
lemma valueIn_eq_transport {A W : Set N.S} [SimplyConnectedSpace W] (hAW : A ⊆ W) {y z : N.S}
    (h : JoinedIn A y z) : N.valueIn x₀ A y z = transport (MonoidHom.id (FundamentalGroup N.S x₀))
      ⟨((↑) : W → N.S), continuous_subtype_val⟩ ⟨y, hAW h.source_mem⟩ ⟨z, hAW h.target_mem⟩ := by
  rw [valueIn, dif_pos h]
  exact pathValue_eq_transport (U := W) (a := ⟨y, hAW h.source_mem⟩)
    (b := ⟨z, hAW h.target_mem⟩) h.somePath fun t => hAW (h.somePath_mem t)

omit [PathConnectedSpace N.S] in
lemma joinedIn_site_cellOn {a : Fin N.n} (hd : N.Deep a) {y : N.S} (hy : (y : V) ∈ N.cell a) :
    JoinedIn (N.cellOn a) (N.siteOn a) y := by
  have h := hd.joinedIn_site hy
  exact ⟨⟨⟨fun t => ⟨h.somePath t, (h.somePath_mem t).1⟩, h.somePath.continuous.subtype_mk _⟩,
    Subtype.ext h.somePath.source, Subtype.ext h.somePath.target⟩, h.somePath_mem⟩

omit [PathConnectedSpace N.S] in
lemma joinedIn_sites {a b : Fin N.n} {z : N.S} (hda : N.Deep a) (hdb : N.Deep b)
    (ha : (z : V) ∈ N.cell a) (hb : (z : V) ∈ N.cell b) :
    JoinedIn (N.cellOn a ∪ N.cellOn b) (N.siteOn a) (N.siteOn b) :=
  ((joinedIn_site_cellOn hda ha).mono subset_union_left).trans
    ((joinedIn_site_cellOn hdb hb).symm.mono subset_union_right)

omit [PathConnectedSpace N.S] in
/-- Round a point near the core lies a simply connected piece containing the cells at it. -/
lemma exists_piece {z : N.S} (hn : N.Near 7 (z : V)) :
    ∃ W : Set N.S, SimplyConnectedSpace W ∧ (∀ y : N.S, ‖(y : V) - z‖ < 5 → y ∈ W) ∧
      ∀ a, (z : V) ∈ N.cell a → N.cellOn a ⊆ W := by
  obtain ⟨W, hWS, hW, hball⟩ := exists_simplyConnected z.2 (hn.mono (by norm_num))
  refine ⟨Subtype.val ⁻¹' W, ?_, fun y hy => hball y y.2 hy, fun a ha y hy => hball y y.2 ?_⟩
  · have := hW.simplyConnectedSpace
    let e : (Subtype.val ⁻¹' W : Set N.S) ≃ₜ W :=
      { toFun := fun y => ⟨y.1.1, y.2⟩
        invFun := fun y => ⟨⟨y.1, hWS y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    exact e.toHomotopyEquiv.simplyConnectedSpace
  · have hd := deep_of_mem_cell hn le_rfl ha
    have h1 := hd.dist_lt_one hy
    have h2 := hd.dist_lt_one ha
    have := norm_sub_le_norm_sub_add_norm_sub (y : V) (N.site a) z
    rw [norm_sub_rev (N.site a) (z : V)] at this
    linarith

variable (x₀)

/-- The value of the step between the sites of two cells, in a gauge at the sites. -/
def gaugedValue (σ : Fin N.n → FundamentalGroup N.S x₀) (a b : Fin N.n) :
    FundamentalGroup N.S x₀ :=
  σ a * N.valueIn x₀ (N.cellOn a ∪ N.cellOn b) (N.siteOn a) (N.siteOn b) * (σ b)⁻¹

variable {x₀}

/-- Steps between the cells at one point of the core compose. -/
lemma gaugedValue_mul (σ : Fin N.n → FundamentalGroup N.S x₀) {z : N.S} (hz : (z : V) ∈ N.K)
    {a b c : Fin N.n} (ha : (z : V) ∈ N.cell a) (hb : (z : V) ∈ N.cell b)
    (hc : (z : V) ∈ N.cell c) :
    gaugedValue x₀ σ a b * gaugedValue x₀ σ b c = gaugedValue x₀ σ a c := by
  have hn : N.Near 7 (z : V) := near_of_mem hz (by norm_num)
  obtain ⟨W, _, -, hW⟩ := exists_piece hn
  have hd : ∀ {e}, (z : V) ∈ N.cell e → N.Deep e := fun he => deep_of_mem_cell hn le_rfl he
  have e : ∀ {u v}, (hu : (z : V) ∈ N.cell u) → (hv : (z : V) ∈ N.cell v) →
      N.valueIn x₀ (N.cellOn u ∪ N.cellOn v) (N.siteOn u) (N.siteOn v) =
        transport (MonoidHom.id (FundamentalGroup N.S x₀))
          ⟨((↑) : W → N.S), continuous_subtype_val⟩
          ⟨N.siteOn u, hW u hu (site_mem_cell u)⟩ ⟨N.siteOn v, hW v hv (site_mem_cell v)⟩ :=
    fun hu hv => valueIn_eq_transport (union_subset (hW _ hu) (hW _ hv))
      (joinedIn_sites (hd hu) (hd hv) hu hv)
  rw [gaugedValue, gaugedValue, gaugedValue, e ha hb, e hb hc, e ha hc, ← transport_mul _
    (⟨N.siteOn a, hW a ha (site_mem_cell a)⟩ : W) ⟨N.siteOn b, hW b hb (site_mem_cell b)⟩
    ⟨N.siteOn c, hW c hc (site_mem_cell c)⟩]
  group

variable (T : N.SideSet) (σ : Fin N.n → FundamentalGroup N.S x₀)

/-- The gauge is compatible with the sides left out: their values are trivial. -/
def IsGauge : Prop := ∀ a b, N.Adj a b → T.rel a b → gaugedValue x₀ σ a b = 1

variable {T σ}

lemma gaugedValue_self {z : N.S} (hz : (z : V) ∈ N.K) {a : Fin N.n} (ha : (z : V) ∈ N.cell a) :
    gaugedValue x₀ σ a a = 1 :=
  mul_eq_right.1 (gaugedValue_mul σ hz ha ha ha)

lemma lift_letter (hK : N.K ⊆ N.S) (hT : IsGauge T σ) {z : V} (hz : z ∈ N.K) {a b : Fin N.n}
    (ha : z ∈ N.cell a) (hb : z ∈ N.cell b) (hab : N.Adj a b) :
    FreeGroup.lift (fun e : Arc T => gaugedValue x₀ σ e.1.1 e.1.2)
      (FreeGroup.mk (letter T a b)) = gaugedValue x₀ σ a b := by
  have hn : N.Near 7 z := near_of_mem hz (by norm_num)
  have hda := deep_of_mem_cell hn le_rfl ha
  have hdb := deep_of_mem_cell hn le_rfl hb
  by_cases ht : T.rel a b
  · rw [hT a b hab ht, show letter T a b = [] from ?_]
    · exact map_one _
    · unfold letter
      rw [dif_neg (by tauto), dif_neg (fun h => h.2.2.2.2 (T.symm _ _ ht))]
  rcases hab.1.lt_or_gt with h | h
  · rw [show letter T a b = [(⟨(a, b), h, hab, hda, hdb, ht⟩, true)] by
      unfold letter; rw [dif_pos ⟨h, hab, hda, hdb, ht⟩]]
    simp [FreeGroup.lift_mk]
  · have ht' : ¬ T.rel b a := fun h => ht (T.symm _ _ h)
    rw [show letter T a b = [(⟨(b, a), h, hab.symm, hdb, hda, ht'⟩, false)] by
      unfold letter
      rw [dif_neg (fun h' => absurd h'.1 (not_lt_of_gt h)), dif_pos ⟨h, hab.symm, hdb, hda, ht'⟩]]
    have hself := gaugedValue_self (x₀ := x₀) (σ := σ) (z := ⟨z, hK hz⟩) hz ha
    rw [← gaugedValue_mul σ (z := ⟨z, hK hz⟩) hz ha hb ha] at hself
    simp [FreeGroup.lift_mk, inv_eq_of_mul_eq_one_left hself]

lemma lift_initialWord (hK : N.K ⊆ N.S) (hT : IsGauge T σ) (p : N.CoreCorner) (i : ℕ) :
    FreeGroup.lift (fun e : Arc T => gaugedValue x₀ σ e.1.1 e.1.2)
      (FreeGroup.mk (initialWord T p i)) = gaugedValue x₀ σ (ring p 0) (ring p i) := by
  induction i with
  | zero =>
    rw [gaugedValue_self (z := ⟨p.1, hK p.2.2⟩) p.2.2 ((isRing p).mem_cell 0)]
    exact map_one _
  | succ i ih =>
    rw [initialWord, ← FreeGroup.mul_mk, map_mul, ih,
      lift_letter hK hT p.2.2 ((isRing p).mem_cell i) ((isRing p).mem_cell _) ((isRing p).adj i),
      gaugedValue_mul σ (z := ⟨p.1, hK p.2.2⟩) p.2.2 ((isRing p).mem_cell 0)
        ((isRing p).mem_cell i) ((isRing p).mem_cell _)]

/-- The map from the group of the corners to the fundamental group by paths between sites. -/
def toLoops (hK : N.K ⊆ N.S) (hT : IsGauge T σ) : CellGroup T →* FundamentalGroup N.S x₀ :=
  PresentedGroup.toGroup (f := fun e : Arc T => gaugedValue x₀ σ e.1.1 e.1.2) (by
    rintro _ ⟨p, rfl⟩
    change FreeGroup.lift _ (FreeGroup.mk (word T p)) = 1
    rw [word, lift_initialWord hK hT, show ring p (ringLength p) = ring p 0 by
      simpa using (isRing p).periodic 0]
    exact gaugedValue_self (z := ⟨p.1, hK p.2.2⟩) p.2.2 ((isRing p).mem_cell 0))

lemma toLoops_mk (hK : N.K ⊆ N.S) (hT : IsGauge T σ) (L : List (Arc T × Bool)) :
    toLoops hK hT (PresentedGroup.mk _ (FreeGroup.mk L)) =
      FreeGroup.lift (fun e : Arc T => gaugedValue x₀ σ e.1.1 e.1.2) (FreeGroup.mk L) := rfl

lemma toLoops_passValue (hK : N.K ⊆ N.S) (hT : IsGauge T σ) {z : V} (hz : z ∈ N.K)
    {a b : Fin N.n} (ha : z ∈ N.cell a) (hb : z ∈ N.cell b) :
    toLoops hK hT (passValue T a b) = gaugedValue x₀ σ a b := by
  by_cases hadj : N.Adj a b
  · rw [passValue_of_adj T hadj, stepValue, toLoops_mk, lift_letter hK hT hz ha hb hadj]
  rcases eq_or_ne a b with rfl | hab
  · rw [passValue_self, map_one, gaugedValue_self (z := ⟨z, hK hz⟩) hz ha]
  have hc : N.IsCorner z := by
    by_contra hc
    exact hadj ((deep_of_mem_cell (near_of_mem hz (r := 7) (by norm_num)) le_rfl
      ha).adj_of_not_isCorner hab.symm ⟨ha, hb⟩ hc)
  let p : N.CoreCorner := ⟨z, hc, hz⟩
  obtain ⟨i, -, rfl⟩ := (isRing p).exists_index a ha
  obtain ⟨j, -, rfl⟩ := (isRing p).exists_index b hb
  rw [passValue_ring, map_mul, map_inv, initialValue, initialValue, toLoops_mk, toLoops_mk,
    lift_initialWord hK hT, lift_initialWord hK hT,
    ← gaugedValue_mul σ (z := ⟨z, hK hz⟩) hz ((isRing p).mem_cell 0) ha ((isRing p).mem_cell j),
    inv_mul_cancel_left]

section Core

variable (hK : N.K ⊆ N.S)
include hK

omit [PathConnectedSpace N.S] in
lemma exists_core_cell (y : N.K) : ∃ a, (y : V) ∈ N.cell a :=
  exists_mem_cell (hK y.2) (near_of_mem y.2 (by norm_num))

/-- The chosen cell at a point of the core. -/
def cellAt (y : N.K) : Fin N.n := (exists_core_cell hK y).choose

omit [PathConnectedSpace N.S] in
lemma mem_cellAt (y : N.K) : (y : V) ∈ N.cell (cellAt hK y) := (exists_core_cell hK y).choose_spec

omit [PathConnectedSpace N.S] hK in
/-- The points near a point of the core that lie only in its cells. -/
def coreNhd (z : N.K) : Set N.K :=
  {y | (∀ a, (y : V) ∈ N.cell a → (z : V) ∈ N.cell a) ∧ ‖(y : V) - z‖ < 1}

omit [PathConnectedSpace N.S] hK in
lemma isOpen_coreNhd (z : N.K) : IsOpen (coreNhd z) := by
  refine isOpen_iff_eventually.2 fun y hy => ?_
  have h1 := (continuous_subtype_val (p := (· ∈ N.K))).continuousAt (x := y) |>.eventually
    (eventually_cell_subset (N := N) (y : V))
  have h2 : ∀ᶠ w : N.K in 𝓝 y, ‖(w : V) - z‖ < 1 :=
    (continuous_subtype_val.sub continuous_const).norm.continuousAt.eventually (Iio_mem_nhds hy.2)
  filter_upwards [h1, h2] with w hw hw'
  exact ⟨fun a ha => hy.1 a (hw a ha), hw'⟩

omit [PathConnectedSpace N.S] hK in
lemma mem_coreNhd_self (z : N.K) : z ∈ coreNhd z := ⟨fun _ h => h, by simp⟩

/-- The inclusion of the core in the surface. -/
def coreInclusion : C(N.K, N.S) :=
  ⟨fun y => ⟨y, hK y.2⟩, continuous_subtype_val.subtype_mk _⟩

omit [PathConnectedSpace N.S] in
/-- The value in the presented group of paths in the core, with its value on short paths. -/
theorem exists_coreCharacter (T : N.SideSet) :
    ∃ Φ : ∀ {a b : N.K}, Quotient a b → CellGroup T, IsPathCharacter Φ ∧
      ∀ z {a b : N.K} (p : Path a b), range p ⊆ coreNhd z →
        Φ (Path.Homotopic.Quotient.mk p) = passValue T (cellAt hK a) (cellAt hK b) :=
  exists_isPathCharacter_of_localCocycle isOpen_coreNhd mem_coreNhd_self
    (fun a b => passValue T (cellAt hK a) (cellAt hK b))
    fun z a ha b hb c hc => passValue_mul T z.2 (ha.1 _ (mem_cellAt hK a))
      (hb.1 _ (mem_cellAt hK b)) (hc.1 _ (mem_cellAt hK c))

/-- The gauge at a point of the core. -/
def pointGauge (σ : Fin N.n → FundamentalGroup N.S x₀) (y : N.K) : FundamentalGroup N.S x₀ :=
  σ (cellAt hK y) * N.valueIn x₀ (N.cellOn (cellAt hK y)) (N.siteOn (cellAt hK y))
    (coreInclusion hK y)

/-- The paths between sites recover the class of a path in the core. -/
theorem toLoops_coreCharacter (hT : IsGauge T σ)
    {Φ : ∀ {a b : N.K}, Quotient a b → CellGroup T} (hΦ : IsPathCharacter Φ)
    (hsmall : ∀ z {a b : N.K} (p : Path a b), range p ⊆ coreNhd z →
      Φ (Path.Homotopic.Quotient.mk p) = passValue T (cellAt hK a) (cellAt hK b))
    {a b : N.K} (P : Quotient a b) :
    toLoops hK hT (Φ P) = pointGauge hK σ a *
      pathValue (MonoidHom.id _) (P.map (coreInclusion hK)) * (pointGauge hK σ b)⁻¹ := by
  refine IsPathCharacter.ext (Φ := fun {a b} P => toLoops hK hT (Φ P))
    (Ψ := fun {a b} P => pointGauge hK σ a *
      pathValue (MonoidHom.id _) (P.map (coreInclusion hK)) * (pointGauge hK σ b)⁻¹)
    isOpen_coreNhd mem_coreNhd_self ?_ ?_ ?_ P
  · intro u v w p q
    exact (congrArg (toLoops hK hT) (hΦ p q)).trans (map_mul _ _ _)
  · intro u v w p q
    change pointGauge hK σ u * pathValue _ ((p.trans q).map _) * (pointGauge hK σ w)⁻¹ = _
    rw [show (p.trans q).map (coreInclusion hK) =
      (p.map (coreInclusion hK)).trans (q.map (coreInclusion hK)) by
        induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
        induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
        rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
          ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
          ← Path.Homotopic.Quotient.mk_trans, Path.map_trans], pathValue_trans]
    group
  intro z u v p hp
  show toLoops hK hT (Φ (Path.Homotopic.Quotient.mk p)) = _
  have hu := (hp ⟨0, p.source⟩ : u ∈ coreNhd z)
  have hv := (hp ⟨1, p.target⟩ : v ∈ coreNhd z)
  have hzu := hu.1 _ (mem_cellAt hK u)
  have hzv := hv.1 _ (mem_cellAt hK v)
  rw [hsmall z p hp, toLoops_passValue hK hT z.2 hzu hzv]
  have hn : N.Near 7 (z : V) := near_of_mem z.2 (by norm_num)
  obtain ⟨W, _, hball, hW⟩ := exists_piece (z := coreInclusion hK z) hn
  let f : C(W, N.S) := ⟨(↑), continuous_subtype_val⟩
  have hmem : ∀ t, coreInclusion hK (p t) ∈ W := fun t => hball _
    (show ‖(p t : V) - z‖ < 5 from (hp ⟨t, rfl⟩).2.trans (by norm_num))
  have hp' : pathValue (MonoidHom.id (FundamentalGroup N.S x₀))
      ((Path.Homotopic.Quotient.mk p).map (coreInclusion hK)) = transport (MonoidHom.id _) f
        ⟨coreInclusion hK u, by simpa using hmem 0⟩
        ⟨coreInclusion hK v, by simpa using hmem 1⟩ := by
    rw [← Path.Homotopic.Quotient.mk_map]
    exact pathValue_eq_transport (U := W) (a := ⟨_, by simpa using hmem 0⟩)
      (b := ⟨_, by simpa using hmem 1⟩) (p.map (coreInclusion hK).continuous) fun t => hmem t
  have hdu := deep_of_mem_cell hn le_rfl hzu
  have hdv := deep_of_mem_cell hn le_rfl hzv
  rw [pointGauge, pointGauge, hp', gaugedValue,
    valueIn_eq_transport (W := W) (union_subset (hW _ hzu) (hW _ hzv))
      (joinedIn_sites hdu hdv (z := coreInclusion hK z) hzu hzv),
    valueIn_eq_transport (W := W) (hW _ hzu)
      (joinedIn_site_cellOn hdu (y := coreInclusion hK u) (mem_cellAt hK u)),
    valueIn_eq_transport (W := W) (hW _ hzv)
      (joinedIn_site_cellOn hdv (y := coreInclusion hK v) (mem_cellAt hK v))]
  rw [← transport_mul f (⟨N.siteOn (cellAt hK u), _⟩ : W)
    ⟨coreInclusion hK u, by simpa using hmem 0⟩
      ⟨N.siteOn (cellAt hK v), _⟩,
    ← transport_mul f (⟨coreInclusion hK u, by simpa using hmem 0⟩ : W)
      ⟨coreInclusion hK v, by simpa using hmem 1⟩ ⟨N.siteOn (cellAt hK v), _⟩,
    ← transport_inv f (⟨N.siteOn (cellAt hK v), _⟩ : W)
      ⟨coreInclusion hK v, by simpa using hmem 1⟩, mul_inv_rev]
  simp only [f]
  group

omit hK in
/-- A loop whose value is trivial is trivial. -/
lemma eq_refl_of_pathValue_eq_one {y : N.S} (q : Quotient y y)
    (h : pathValue (MonoidHom.id (FundamentalGroup N.S x₀)) q = 1) :
    q = Path.Homotopic.Quotient.refl y := by
  have h1 : pathValue (MonoidHom.id (FundamentalGroup N.S x₀)) q =
      pathValue (MonoidHom.id _) (Path.Homotopic.Quotient.refl y) := by
    have hr : pathValue (MonoidHom.id (FundamentalGroup N.S x₀))
        (Path.Homotopic.Quotient.refl y) = 1 := by
      have := pathValue_trans (MonoidHom.id (FundamentalGroup N.S x₀))
        (Path.Homotopic.Quotient.refl y) (Path.Homotopic.Quotient.refl y)
      rw [Path.Homotopic.Quotient.refl_trans] at this
      exact mul_eq_left.1 this.symm
    rw [h, hr]
  simp only [pathValue, MonoidHom.id_apply, inv_inj, basedLoop] at h1
  have h2 : ((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ y)).trans q).trans
      (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ y)).symm =
      ((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ y)).trans
        (Path.Homotopic.Quotient.refl y)).trans
        (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ y)).symm := h1
  have h3 := congrArg (fun r =>
      ((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ y)).symm.trans r).trans
        (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ y))) h2
  simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl, ← Path.Homotopic.Quotient.trans_assoc
      (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ y)).symm,
      Path.Homotopic.Quotient.refl_trans] using h3

/-- A homotopy of the identity into the core makes the fundamental group a subgroup of the group
of the corners; with a gauge, that group maps back onto it. -/
theorem exists_injective_hom (T : N.SideSet) (σ : Fin N.n → FundamentalGroup N.S x₀)
    (hT : IsGauge T σ) {Φ : ∀ {a b : N.K}, Quotient a b → CellGroup T} (hΦ : IsPathCharacter Φ)
    (hsmall : ∀ z {a b : N.K} (p : Path a b), range p ⊆ coreNhd z →
      Φ (Path.Homotopic.Quotient.mk p) = passValue T (cellAt hK a) (cellAt hK b))
    (h : C(N.S, N.K))
    (hh : ((coreInclusion hK).comp h).Homotopic (ContinuousMap.id N.S)) :
    ∃ F : FundamentalGroup N.S x₀ →* CellGroup T, Function.Injective F ∧
      ∀ γ, F γ = (Φ (FundamentalGroup.map h x₀ γ))⁻¹ := by
  let F : FundamentalGroup N.S x₀ →* CellGroup T := MonoidHom.mk'
    (fun γ => (Φ ((FundamentalGroup.map h x₀ γ)))⁻¹) fun γ δ => by
      rw [map_mul, FundamentalGroup.mul_def]
      exact (congrArg (·⁻¹) (hΦ _ _)).trans (mul_inv_rev _ _)
  refine ⟨F, (injective_iff_map_eq_one F).2 fun γ hγ => ?_, fun _ => rfl⟩
  have hγ' : Φ (FundamentalGroup.map h x₀ γ) = 1 := inv_eq_one.1 hγ
  have h1 := toLoops_coreCharacter hK hT hΦ hsmall (FundamentalGroup.map h x₀ γ)
  rw [hγ', map_one, eq_comm, mul_inv_eq_one] at h1
  have h2 := eq_refl_of_pathValue_eq_one _ (mul_eq_left.1 h1)
  let e : ContinuousMap.HomotopyEquiv N.S N.S :=
    ⟨(coreInclusion hK).comp h, ContinuousMap.id N.S, by simpa using hh,
    by simpa using hh⟩
  have hinj : Function.Injective (FundamentalGroup.map ((coreInclusion hK).comp h) x₀) :=
    ((FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).fullyFaithfulFunctor.map_bijective _ _).1
  refine hinj ?_
  rw [map_one]
  change Path.Homotopic.Quotient.map γ ((coreInclusion hK).comp h) = _
  rw [Path.Homotopic.Quotient.map_comp]
  exact h2

end Core

end SiteNet

end Canon.SurfaceCells
