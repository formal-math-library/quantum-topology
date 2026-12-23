import Mathlib.Algebra.EuclideanDomain.Defs
import Canon.Lemmas.AlgebraicGeometry.OpenDenseDimension
import Canon.Lemmas.ClassicalLanglands.Schubert.Cone.Basic
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.DeltaCount
import Canon.Lemmas.Topology.TopDimensionalComponents
import Mathlib.Tactic.Clean

/-!
# Classes of the top-dimensional parts in the critical degree

Let a D-module be, on opens covering a locally closed `Z` of dimension at most `d`, the delta
module of the zero locus of exactly `s` of `n` coordinates. In degree `2 n - s - 2 d` its
extensions by `O` with supports in `Z` have dimension at least the number of points of `Z` whose
closures meet `Z` in dimension `d`: the class of an open piece round such a point comes from the
closed part it spans, and these classes restrict to zero on the other pieces.

## Main results

* `LanglandsSatake.card_le_finrank_ext_of_delta_cover`: the lower bound.
-/

universe u v

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Topology DerivedGeometry
  ClassicalLanglands LanglandsStatement Semipurity SatakePackage.Semipurity

noncomputable section

namespace SatakePackage.LanglandsSatake

open SatakePackage

section Topology

variable {T : Type v} [TopologicalSpace T] {Z : Set T} {d : ℕ}

/-- A point spanning a subset of full dimension spans the same as each point specialising to it. -/
theorem closure_singleton_eq_of_le_topologicalKrullDim [T0Space T] {η η' : T} (hη : η ∈ Z)
    (hη' : η' ∈ Z) (hdim : topologicalKrullDim Z ≤ (d : WithBot ℕ∞))
    (hd : (d : WithBot ℕ∞) ≤ topologicalKrullDim ↥(Z ∩ closure {η})) (h : η ∈ closure {η'}) :
    η = η' := by
  let a : Z := ⟨η, hη⟩
  let b : Z := ⟨η', hη'⟩
  have hab : a ∈ closure ({b} : Set Z) := closure_subtype.2 (by simpa [a, b] using h)
  have hsub : closure ({a} : Set Z) ⊆ closure {b} :=
    closure_minimal (Set.singleton_subset_iff.2 hab) isClosed_closure
  have himg : Subtype.val '' closure ({a} : Set Z) = Z ∩ closure {η} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, by simpa [a] using closure_subtype.1 hy⟩
    · exact fun hx => ⟨⟨x, hx.1⟩, closure_subtype.2 (by simpa [a] using hx.2), rfl⟩
  have heq := IsIrreducible.eq_of_le_topologicalKrullDim (e := d) isIrreducible_singleton.closure
    isClosed_closure isIrreducible_singleton.closure isClosed_closure hsub
    ((himg ▸ hd).trans_eq (IsHomeomorph.topologicalKrullDim_eq _
      (IsEmbedding.subtypeVal.homeomorphImage _).isHomeomorph).symm)
    (IsInducing.subtypeVal.topologicalKrullDim_le.trans hdim)
  have hba : b ∈ closure ({a} : Set Z) := heq.symm ▸ subset_closure rfl
  have h' : η' ∈ closure ({η} : Set T) := by simpa [a, b] using closure_subtype.1 hba
  exact ((specializes_iff_mem_closure.2 h').antisymm (specializes_iff_mem_closure.2 h)).eq

/-- Outside a neighbourhood of the point spanning it a subset of finite dimension is smaller. -/
theorem exists_topologicalKrullDim_lt {η : T} {C R : Set T} (hη : η ∈ C)
    (hC : C ⊆ closure {η}) (hdim : topologicalKrullDim C ≤ (d : WithBot ℕ∞)) {O : Set T}
    (hO : IsOpen O) (hηO : η ∈ O) (hRC : R ⊆ C) (hRO : Disjoint R O) (hne : R.Nonempty) :
    ∃ e : ℕ, e < d ∧ topologicalKrullDim R ≤ (e : WithBot ℕ∞) := by
  let a : C := ⟨η, hη⟩
  let top : IrreducibleCloseds C := ⟨closure {a}, isIrreducible_singleton.closure, isClosed_closure⟩
  have htop : ∀ y : C, y ∈ closure ({a} : Set C) := fun y =>
    closure_subtype.2 (by simpa [a] using hC y.2)
  let i : R → C := Set.inclusion hRC
  have hi : IsInducing i := (IsEmbedding.inclusion hRC).isInducing
  have hlt : ∀ W : IrreducibleCloseds R, IrreducibleCloseds.map i hi.continuous W < top :=
      fun W => by
    refine lt_of_le_of_ne (fun y _ => htop y) fun h => ?_
    have hmem : a ∈ closure (i '' (W : Set R)) :=
      (congrArg SetLike.coe h).symm.subset (subset_closure rfl)
    obtain ⟨x, hxO, y, -, rfl⟩ := mem_closure_iff.1 hmem _
      (hO.preimage continuous_subtype_val) hηO
    exact Set.disjoint_left.1 hRO y.2 hxO
  have hh : Order.height top ≤ (d : ℕ∞) := WithBot.coe_le_coe.1
    (top.height_le_topologicalKrullDim.trans
      (IsInducing.subtypeVal.topologicalKrullDim_le.trans hdim))
  have hW : ∀ W : IrreducibleCloseds R, Order.height W + 1 ≤ (d : ℕ∞) := fun W =>
    (add_le_add_left (Order.height_le_height_apply_of_strictMono _
      (IrreducibleCloseds.map_strictMono_of_isInducing hi) W) 1).trans
      ((Order.height_add_one_le (hlt W)).trans hh)
  obtain ⟨x, hx⟩ := hne
  have hd : d ≠ 0 := fun h0 => by
    have := hW ⟨closure {⟨x, hx⟩}, isIrreducible_singleton.closure, isClosed_closure⟩
    simp [h0] at this
  refine ⟨d - 1, Nat.sub_lt (Nat.pos_of_ne_zero hd) one_pos, ?_⟩
  have : Nonempty (IrreducibleCloseds R) :=
    ⟨⟨closure {⟨x, hx⟩}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  rw [topologicalKrullDim, Order.krullDim_eq_iSup_height_of_nonempty]
  refine (WithBot.coe_le_coe.2 (iSup_le fun W => ?_)).trans_eq (WithBot.coe_natCast (d - 1))
  have h := hW W
  rw [← Nat.succ_pred_eq_of_ne_zero hd, Nat.cast_succ] at h
  exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 h

/-- A point of a locally closed subset of a Noetherian space to which no other point of it
specialises has a neighbourhood in which the subset is the closure of the point. -/
theorem exists_isOpen_inter_eq_closure [QuasiSober T] [NoetherianSpace T]
    (hZ : IsLocallyClosed Z) {η : T} (hη : η ∈ Z)
    (hmax : ∀ η' ∈ Z, η ∈ closure {η'} → η = η') :
    ∃ W : Set T, IsOpen W ∧ η ∈ W ∧ W ∩ Z = W ∩ closure {η} := by
  obtain ⟨S, hS, hcl, hirr, hun⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (isClosed_closure (s := Z))
  refine ⟨coborder Z \ ⋃ C ∈ {C ∈ S | η ∉ C}, C, hZ.isOpen_coborder.sdiff
    ((hS.subset fun C h => h.1).isClosed_biUnion fun C h => hcl C h.1),
    ⟨subset_coborder hη, by simp⟩, ?_⟩
  refine subset_antisymm (fun x hx => ⟨hx.1, ?_⟩) fun x hx => ⟨hx.1, coborder_inter_closure.subset
    ⟨hx.1.1, closure_mono (Set.singleton_subset_iff.2 hη) hx.2⟩⟩
  obtain ⟨C, hC, hxC⟩ := hun.subset (subset_closure hx.2)
  have hηC : η ∈ C := by_contra fun h => hx.1.2 (Set.mem_biUnion ⟨hC, h⟩ hxC)
  have hg := (hirr C hC).isGenericPoint_genericPoint (hcl C hC)
  have hsp := hg.specializes hηC
  obtain hζ := hmax _ (coborder_inter_closure.subset
    ⟨hsp.mem_open hZ.isOpen_coborder (subset_coborder hη),
      hun.symm.subset ⟨C, hC, hg.mem⟩⟩) (specializes_iff_mem_closure.1 hsp)
  rw [hζ, show closure ({(hirr C hC).genericPoint} : Set T) = C from hg.def]
  exact hxC

end Topology

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [NoetherianSpace X.left]
  [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {Z : Set X.left} {n s d q : ℕ}

attribute [local instance] sectionsAlgebra operatorsRing

/-- Round a point spanning a part of top dimension there is an open piece on which the extensions
in the critical degree are a line. -/
theorem exists_isOpen_piece_line (hM : IsCoherentDModule M) (hZ : IsLocallyClosed Z)
    (hcov : ∀ x ∈ Z, ∃ U : X.left.Opens, x ∈ U ∧ HasDeltaChart M Z n s U)
    (hdim : topologicalKrullDim Z ≤ (d : WithBot ℕ∞)) (hq : q + s + 2 * d = 2 * n) {η : X.left}
    (hη : η ∈ Z) (hd : (d : WithBot ℕ∞) ≤ topologicalKrullDim ↥(Z ∩ closure {η})) :
    ∃ O : Set X.left, IsOpen O ∧ η ∈ O ∧ O ∩ Z ⊆ closure {η} ∧
      ∀ W ⊆ O, IsOpen W → η ∈ W → ∃ O' ⊆ W, IsOpen O' ∧ η ∈ O' ∧
        ∀ hY : IsLocallyClosed (O' ∩ Z),
          Nonempty (Ext.{u} ((extendByZero hY).obj M) (structureModule X) q ≃ₗ[k] k) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hmax := fun η' (hη' : η' ∈ Z) h =>
    closure_singleton_eq_of_le_topologicalKrullDim hη hη' hdim hd h
  obtain ⟨W₀, hW₀, hηW₀, hWZ⟩ := exists_isOpen_inter_eq_closure hZ hη hmax
  refine ⟨W₀, hW₀, hηW₀, hWZ.subset.trans Set.inter_subset_right, fun W hWW₀ hW hηW => ?_⟩
  obtain ⟨U, hηU, hchart⟩ := hcov η hη
  obtain ⟨g₀, hg₀W, hηg₀⟩ := hchart.1.exists_basicOpen_le (V := ⟨W, hW⟩) ⟨η, hηW⟩ hηU
  obtain ⟨hU₁, c₁, S, rfl, hSZ, ⟨E⟩⟩ := hchart.basicOpen hM.isQuasicoherent g₀
  obtain ⟨g, hηg, c, m, emb, hcoord, hSe, heq, hI, hm⟩ := exists_adapted_piece hU₁ c₁ hηg₀
    (Z := Z) (by
      rw [← Set.inter_eq_left.2 (show (X.left.basicOpen g₀ : Set X.left) ⊆ W₀ from
          fun y hy => hWW₀ (hg₀W hy)), Set.inter_assoc, hWZ, ← Set.inter_assoc])
    S fun i hi => Set.disjoint_left.1 (hSZ i hi) hη
  refine ⟨_, fun x hx => hg₀W (X.left.basicOpen_le g hx), (X.left.basicOpen g).isOpen, hηg,
    fun hY => ?_⟩
  have hV := hU₁.basicOpen g
  have : Algebra.Smooth k Γ(X.left, X.left.basicOpen g) := smooth_sections (k := k) hV
  have : IsNoetherianRing Γ(X.left, X.left.basicOpen g) :=
    Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨E'⟩ := nonempty_deltaEquiv_basicOpen hU₁ c₁ g S hM.isQuasicoherent E
  have hrel := deltaRelations_eq_of_coord_eq hV (basicOpenCoordinates X hU₁ g c₁) c (S := S)
    fun i hi => hcoord i hi
  have hcl : (X.left.basicOpen g : Set X.left) ∩ closure {η} ⊆
      (X.left.basicOpen g : Set X.left) ∩ Z := fun x hx =>
    ⟨hx.1, (hWZ.superset ⟨hWW₀ (hg₀W (X.left.basicOpen_le g hx.1)), hx.2⟩).2⟩
  have hle : d ≤ n - m := by
    have h := (hd.trans (IsEmbedding.inclusion
        (Set.inter_subset_right : Z ∩ closure {η} ⊆ _)).isInducing.topologicalKrullDim_le).trans
      (topologicalKrullDim_le_inter_of_isOpen X.hom isClosed_closure isIrreducible_singleton.closure
        (X.left.basicOpen g).isOpen ⟨η, subset_closure rfl, hηg⟩)
    have h' := h.trans ((IsEmbedding.inclusion (show closure {η} ∩ (X.left.basicOpen g : Set X.left)
      ⊆ (X.left.basicOpen g : Set X.left) ∩ Z from fun x hx => hcl ⟨hx.2, hx.1⟩)).isInducing
        |>.topologicalKrullDim_le)
    rw [heq] at h'
    exact_mod_cast h'.trans (topologicalKrullDim_coordinateSubspace_le hV c emb hI)
  have hge : n - m ≤ d := by
    exact_mod_cast hm.trans ((IsEmbedding.inclusion Set.inter_subset_right).isInducing
      |>.topologicalKrullDim_le.trans hdim)
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_embedding emb
  exact nonempty_linearEquiv_deltaModule hV c S emb hSe
    (isChartModule_of_isCoherentDModule _ hV hM)
    ((Submodule.quotEquivOfEq _ _ hrel.symm).trans E') hY heq hI (by omega)

/-- **The lower bound in the critical degree on a subset covered by delta charts of one
codimension.** -/
theorem card_le_finrank_ext_of_delta_cover (hM : IsCoherentDModule M) (hZ : IsLocallyClosed Z)
    (hcov : ∀ x ∈ Z, ∃ U : X.left.Opens, x ∈ U ∧ HasDeltaChart M Z n s U)
    (hdim : topologicalKrullDim Z ≤ (d : WithBot ℕ∞)) (hq : q + s + 2 * d = 2 * n)
    (t : Finset X.left)
    (ht : ∀ η ∈ t, η ∈ Z ∧ (d : WithBot ℕ∞) ≤ topologicalKrullDim ↥(Z ∩ closure {η})) :
    Module.Finite k (Ext.{u} ((extendByZero hZ).obj M) (structureModule X) q) ∧
      t.card ≤ Module.finrank k (Ext.{u} ((extendByZero hZ).obj M) (structureModule X) q) :=
          zeta% reduceProj% clean% by
  classical
  obtain ⟨-, -, hfin, -⟩ := exists_finrank_ext_le_card_of_delta_cover hM hZ
    (fun x hx => let ⟨U, hU, h⟩ := hcov x hx; ⟨U, s, hU, le_rfl, h⟩) hdim hq
  refine ⟨hfin, ?_⟩
  -- disjoint open pieces
  have hne : ∀ η ∈ t, ∀ η' ∈ t, η' ≠ η → η ∉ closure ({η'} : Set X.left) := fun η hη η' hη' h hc =>
    h (closure_singleton_eq_of_le_topologicalKrullDim (ht η hη).1 (ht η' hη').1 hdim
      (ht η hη).2 hc).symm
  choose! W hW hηW hWsub hline using fun η (hη : η ∈ t) =>
    exists_isOpen_piece_line hM hZ hcov hdim hq (ht η hη).1 (ht η hη).2
  choose! O hOW hO hηO hOline using fun η (hη : η ∈ t) =>
    hline η hη (W η \ ⋃ η' ∈ t.erase η, closure {η'}) Set.sdiff_subset
      ((hW η hη).sdiff ((t.erase η).finite_toSet.isClosed_biUnion fun _ _ => isClosed_closure))
      ⟨hηW η hη, by
        simp only [Set.mem_iUnion, not_exists]
        exact fun η' h' => hne η hη η' (Finset.mem_of_mem_erase h') (Finset.ne_of_mem_erase h')⟩
  have hY : ∀ η : t, IsLocallyClosed (O η ∩ Z) := fun η => (hO η η.2).isLocallyClosed.inter hZ
  have hC : ∀ η : t, IsLocallyClosed (closure {(η : X.left)} ∩ Z) := fun η =>
    isClosed_closure.isLocallyClosed.inter hZ
  choose p hp using fun η : t =>
    exists_isCanonical_of_open (hY η) hZ Set.inter_subset_right (hO η η.2) rfl M
  choose c hc using fun η : t =>
    exists_isCanonical_of_closed hZ (hC η) Set.inter_subset_right isClosed_closure rfl M
  let e := fun η : t => hOline η η.2 (hY η)
  let r : Ext.{u} ((extendByZero hZ).obj M) (structureModule X) q →ₗ[k] t → k :=
    LinearMap.pi fun η => (e η).some.toLinearMap.comp
      (LanglandsStatement.extPrecomp (p η) _ q)
  have hr : Function.Surjective r := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← (Pi.basisFun k t).span_eq, Submodule.span_le]
    rintro _ ⟨η, rfl⟩
    have hsub : O η ∩ Z ⊆ closure {(η : X.left)} ∩ Z := fun x hx =>
      ⟨hWsub η η.2 ⟨(hOW η η.2 hx.1).1, hx.2⟩, hx.2⟩
    -- the part spanned by `η` restricts onto the piece
    let R : Set X.left := (closure {(η : X.left)} ∩ Z) \ O η
    have hR : IsLocallyClosed R := (hC η).inter (hO η η.2).isClosed_compl.isLocallyClosed
    have heq : O η ∩ (closure {(η : X.left)} ∩ Z) = O η ∩ Z :=
      subset_antisymm (fun x hx => ⟨hx.1, hx.2.2⟩) fun x hx => ⟨hx.1, hsub hx⟩
    obtain ⟨f, hf⟩ := exists_isCanonical_of_open (hY η) (hC η) hsub (hO η η.2) heq M
    obtain ⟨g, hg⟩ := exists_isCanonical_of_closed (hC η) hR Set.sdiff_subset
      (hO η η.2).isClosed_compl (Set.inter_comm _ _) M
    have hdj : Disjoint (O η ∩ Z) R := Set.disjoint_left.2 fun x hx hx' => hx'.2 hx.1
    have hS := shortExact_of_isCanonical hf hg hdj (subset_antisymm
      (Set.union_subset hsub Set.sdiff_subset) fun x hx =>
        (em (x ∈ O η)).imp (fun h => ⟨h, hx.2⟩) fun h => ⟨hx, h⟩)
    have hzero : Subsingleton (Ext.{u} ((extendByZero hR).obj M) (structureModule X) (q + 1)) := by
      rcases R.eq_empty_or_nonempty with h | h
      · exact subsingleton_of_forall_eq 0 fun α => by
          rw [← Ext.mk₀_id_comp α, (isZero_extendByZero_of_empty hR h M).eq_of_src (𝟙 _) 0,
            Ext.mk₀_zero, Ext.zero_comp]
      · obtain ⟨e', he', hRdim⟩ := exists_topologicalKrullDim_lt (d := d) (η := (η : X.left))
          (C := closure {(η : X.left)} ∩ Z)
          ⟨subset_closure rfl, (ht η η.2).1⟩ Set.inter_subset_left
          ((IsEmbedding.inclusion Set.inter_subset_right).isInducing.topologicalKrullDim_le.trans
            hdim) (hO η η.2) (hηO η η.2) Set.sdiff_subset
          (Set.disjoint_left.2 fun x hx => hx.2) h
        refine subsingleton_ext_of_delta_cover hM hR (n := n) (s := s) (e := e')
          (fun x hx => ?_) hRdim (by omega)
        obtain ⟨U, hxU, hU, cU, S, hS, hSZ, hE⟩ := hcov x hx.1.2
        exact ⟨U, hxU, hU, cU, S, hS,
          fun i hi => (hSZ i hi).mono_left fun y hy => hy.1.2, hE⟩
    obtain ⟨α, hα⟩ := Ext.contravariant_sequence_exact₁ hS (structureModule X)
      ((e η).some.symm 1) (add_comm 1 q) (Subsingleton.elim _ _)
    refine ⟨(Ext.mk₀ (c η)).comp α (zero_add q), funext fun η' => ?_⟩
    change (e η').some ((Ext.mk₀ (p η')).comp ((Ext.mk₀ (c η)).comp α (zero_add q)) (zero_add q)) =
        _
    rw [Ext.mk₀_comp_mk₀_assoc, Pi.basisFun_apply]
    by_cases h : η' = η
    · subst h
      rw [(IsCanonical.comp (hp η') (hc η') fun x hx => hx.1.2).eq hf, hα,
        LinearEquiv.apply_symm_apply, Pi.single_eq_same]
    · have hd' : Disjoint (O η' ∩ Z) (closure {(η : X.left)} ∩ Z) :=
        Set.disjoint_left.2 fun x hx hx' => (hOW η' η'.2 hx.1).2 (Set.mem_biUnion
          (Finset.mem_erase.2 ⟨fun he => h (Subtype.ext he.symm), η.2⟩) hx'.1)
      rw [comp_eq_zero_of_disjoint hd', Ext.mk₀_zero, Ext.zero_comp, map_zero,
        Pi.single_eq_of_ne h]
  simpa using r.finrank_le_finrank_of_surjective hr

end SatakePackage.LanglandsSatake
