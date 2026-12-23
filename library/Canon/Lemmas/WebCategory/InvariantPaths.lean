/-
Invariant tensors have a nonzero coordinate at a dominant weight path.
-/
import Canon.Lemmas.QuantumGroup.Reducibility.ExtremalSigns
import Canon.Lemmas.WebCategory.StrandRealization
import Canon.QuantumGroup.Hopf

/-!
# Invariant tensors and weight paths

Let a strand model be realized by representations of `U_q(𝔤)` in which the labels have weights
and the lowering operators raise a rank of the labels.  A nonzero vector of weight `μ` killed by
all lowering operators has a nonzero coordinate at a list of labels whose final segments have
antidominant weights; for an invariant the initial segments then have dominant weights.  A label
of weight zero that a lowering operator of the node `i` moves to another one only follows a
segment that is off the wall of `i`.

* `Skein.StrandRealization.PathData`: weights, ranks and the labels of weight zero that move.
* `Skein.StrandRealization.PathData.IsPath`: the allowed lists of labels.
* `Skein.StrandRealization.PathData.exists_path`: the statement for lowest weight vectors.
* `Skein.StrandRealization.PathData.exists_path_of_invariant`: the statement for invariants.
* `Skein.StrandRealization.PathData.eq_zero_of_paths`: invariants are determined by their
  coordinates at paths.
-/

universe u v w

open CategoryTheory MonoidalCategory PresentedBicategory TensorProduct QuantumGroup

namespace Skein.StrandRealization

open PlanarWebSignature

variable {K : Type u} [Field K] {I : Type*} {L : Type*} [AddCommGroup L] {q : Kˣ}
  {C : CartanDatum I} {D : LatticeDatum C L} {S : PlanarWebSignature} {Λ : Type w}
  {M : StrandModel K (Piece.dom (S := S)) (Piece.cod (S := S)) Λ}
  (R : StrandRealization M (Uq K q D))

/-- The weights and ranks of the labels, and the labels of weight zero that a lowering operator
moves. -/
structure PathData where
  /-- The weight of a label. -/
  wt : S.Colour → Λ → I → ℤ
  /-- The rank of a label, raised by the lowering operators. -/
  rank : S.Colour → Λ → ℕ
  /-- The labels of weight zero moved by the lowering operator of a node. -/
  Flat : S.Colour → Λ → I → Prop
  /-- The torus acts on the labels by the weights. -/
  coord_K : ∀ c i (x : (R.obj c).V) l, R.coord c ((R.obj c).ρ (Uq.K K q D (D.root i)) x) l =
    ((((q ^ C.d i) ^ wt c l i : Kˣ)) : K) * R.coord c x l
  /-- A lowering operator raises the rank. -/
  coord_F : ∀ c i (x : (R.obj c).V) l', (∀ l, rank c l < rank c l' → R.coord c x l = 0) →
    R.coord c ((R.obj c).ρ (Uq.F K q D i) x) l' = 0
  /-- A flat label has weight zero at its node. -/
  flat_wt : ∀ c l i, Flat c l i → wt c l i = 0
  /-- A flat label goes to a label that nothing else of its rank or above reaches. -/
  flat_move : ∀ c l i, Flat c l i → ∃ l', ∃ a : K, a ≠ 0 ∧
    ∀ x : (R.obj c).V, (∀ m, rank c m < rank c l → R.coord c x m = 0) →
      R.coord c ((R.obj c).ρ (Uq.F K q D i) x) l' = a * R.coord c x l

open Classical in
/-- The slices of a tensor product at the labels of its first factor. -/
noncomputable def slices (c : S.Colour) (W : Type*) [AddCommGroup W] [Module K W] :
    (R.obj c).V ⊗[K] W →ₗ[K] (Λ →₀ W) :=
  (TensorProduct.finsuppScalarLeft K W Λ).toLinearMap ∘ₗ
    TensorProduct.map (R.coord c) LinearMap.id

variable {R}

/-- The slices of a pure tensor. -/
theorem slices_tmul (c : S.Colour) {W : Type*} [AddCommGroup W] [Module K W] (a : (R.obj c).V)
    (w : W) (l : Λ) : R.slices c W (a ⊗ₜ[K] w) l = R.coord c a l • w := by
  simp [slices, TensorProduct.finsuppScalarLeft_apply_tmul_apply]

/-- Slices of the image of a tensor product of maps. -/
theorem slices_map (c : S.Colour) {W : Type*} [AddCommGroup W] [Module K W]
    (f : Module.End K (R.obj c).V) (g : Module.End K W) (z : (R.obj c).V ⊗[K] W) (l : Λ) :
    R.slices c W (TensorProduct.map f g z) l =
      g (TensorProduct.lid K W
        (TensorProduct.map (Finsupp.lapply l ∘ₗ R.coord c ∘ₗ f) LinearMap.id z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]
  | tmul a b => simp [slices_tmul]

/-- A slice as the contraction with a coordinate. -/
theorem lid_map_lapply (c : S.Colour) {W : Type*} [AddCommGroup W] [Module K W]
    (z : (R.obj c).V ⊗[K] W) (l : Λ) :
    TensorProduct.lid K W (TensorProduct.map (Finsupp.lapply l ∘ₗ R.coord c) LinearMap.id z) =
      R.slices c W z l := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]
  | tmul a b => simp [slices_tmul]

/-- The slices lie at the allowed labels. -/
theorem slices_eq_zero_of_not_ok (c : S.Colour) {W : Type*} [AddCommGroup W] [Module K W]
    (z : (R.obj c).V ⊗[K] W) {l : Λ} (hl : ¬M.ok c l) : R.slices c W z l = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb, add_zero]
  | tmul a b =>
    have h : R.coord c a ∈ Finsupp.supported K K {a | M.ok c a} :=
      R.range_coord c ▸ LinearMap.mem_range_self _ a
    rw [slices_tmul, (Finsupp.mem_supported' K _).1 h l hl, zero_smul]

/-- Contraction with a functional reads only the labels where it does not vanish. -/
theorem lid_map_eq_zero (c : S.Colour) {W : Type*} [AddCommGroup W] [Module K W]
    (φ : (R.obj c).V →ₗ[K] K) (p : Λ → Prop)
    (hφ : ∀ x, (∀ l, p l → R.coord c x l = 0) → φ x = 0) (z : (R.obj c).V ⊗[K] W)
    (hz : ∀ l, p l → R.slices c W z l = 0) :
    TensorProduct.lid K W (TensorProduct.map φ LinearMap.id z) = 0 := by
  classical
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (R.coord c)
    (LinearMap.ker_eq_bot.2 (R.coord_injective c))
  have key : TensorProduct.lid K W (TensorProduct.map φ LinearMap.id z) =
      (R.slices c W z).sum fun l y => φ (g (Finsupp.single l 1)) • y := by
    clear hz
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb =>
      rw [map_add, map_add, map_add, ha, hb]
      exact (Finsupp.sum_add_index' (fun l => by simp) (fun l b₁ b₂ => smul_add _ _ _)).symm
    | tmul a b =>
      rw [TensorProduct.map_tmul, TensorProduct.lid_tmul, LinearMap.id_apply]
      have hs : R.slices c W (a ⊗ₜ[K] b) =
          Finsupp.mapRange (fun r : K => r • b) (zero_smul K b) (R.coord c a) :=
        Finsupp.ext fun l => by simp [slices_tmul]
      rw [hs, Finsupp.sum_mapRange_index fun l => by simp]
      simp_rw [smul_smul]
      rw [Finsupp.sum, ← Finset.sum_smul]
      congr 1
      conv_lhs => rw [← LinearMap.id_apply (R := K) a, ← hg, LinearMap.comp_apply,
        ← Finsupp.sum_single (R.coord c a), map_finsuppSum, map_finsuppSum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only []
      rw [← Finsupp.smul_single_one, map_smul, map_smul, smul_eq_mul, mul_comm]
  rw [key, Finsupp.sum]
  refine Finset.sum_eq_zero fun l hl => ?_
  by_cases hok : M.ok c l
  · obtain ⟨x, hx⟩ : Finsupp.single l (1 : K) ∈ LinearMap.range (R.coord c) :=
      R.range_coord c ▸ Finsupp.single_mem_supported K 1 hok
    have hgx : g (Finsupp.single l 1) = x := by
      rw [← hx]; exact LinearMap.congr_fun hg x
    rw [hgx, hφ x (fun m hm => ?_), zero_smul]
    rw [hx, Finsupp.single_eq_of_ne]
    rintro rfl
    exact Finsupp.mem_support_iff.1 hl (hz m hm)
  · exact absurd (slices_eq_zero_of_not_ok c z hok) (Finsupp.mem_support_iff.1 hl)

/-- The coordinates along a word through the slices at the first colour. -/
theorem wordCoord_cons_apply (c : S.Colour) (x : List S.Colour) (z : (tensorWord R.obj (c :: x)).V)
    (l : Λ) (s : List Λ) :
    R.wordCoord (c :: x) z (l :: s) =
      R.wordCoord x (R.slices c (tensorWord R.obj x).V z l) s := by
  induction z using TensorProduct.induction_on with
  | zero => erw [map_zero, map_zero]; simp
  | add a b ha hb =>
    erw [map_add, map_add]
    rw [Finsupp.add_apply, Finsupp.add_apply, map_add, Finsupp.add_apply, ha, hb]
  | tmul a b =>
    erw [R.wordCoord_cons, slices_tmul]
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    generalize R.coord c a = u, R.wordCoord x b = v
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u u' hu hu' => rw [add_tmul, map_add, Finsupp.add_apply, hu, hu', Finsupp.add_apply,
        add_mul]
    | single m r =>
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add v v' hv hv' => rw [tmul_add, map_add, Finsupp.add_apply, hv, hv', Finsupp.add_apply,
          mul_add]
      | single t r' =>
        classical
        rw [consLists_single, Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
        split_ifs with h₁ h₂ h₃ h₄ <;> simp_all

/-- The coordinates along a nonempty word vanish at the empty list. -/
theorem wordCoord_cons_nil (c : S.Colour) (x : List S.Colour)
    (z : (tensorWord R.obj (c :: x)).V) : R.wordCoord (c :: x) z [] = 0 := by
  refine (Finsupp.mem_supported' K _).1 (R.wordCoord_mem (c :: x) z) [] fun h => ?_
  exact absurd h (by simp [StrandModel.states])

namespace PathData

variable (P : R.PathData)

/-- The weight of a list of labels on a word. -/
def total : List S.Colour → List Λ → I → ℤ
  | c :: x, l :: s, i => P.wt c l i + total x s i
  | _, _, _ => 0

/-- The lists of labels whose final segments have antidominant weights, a flat label being
followed by a segment of negative weight at its node. -/
def IsPath : List S.Colour → List Λ → Prop
  | [], [] => True
  | c :: x, l :: s => IsPath x s ∧ (∀ i, P.wt c l i + P.total x s i ≤ 0) ∧
      ∀ i, P.Flat c l i → P.total x s i < 0
  | _, _ => False

variable {P}

/-- The weight of two segments is the sum of their weights. -/
theorem total_append : ∀ {x : List S.Colour} {s : List Λ}, x.length = s.length →
    ∀ (y : List S.Colour) (t : List Λ) (i : I),
      P.total (x ++ y) (s ++ t) i = P.total x s i + P.total y t i
  | [], [], _, y, t, i => by simp [total]
  | c :: x, l :: s, h, y, t, i => by
    simp only [List.cons_append, total, total_append (Nat.succ.inj h) y t i, add_assoc]

/-- Final segments of paths are paths. -/
theorem IsPath.of_append : ∀ {x : List S.Colour} {s : List Λ}, x.length = s.length →
    ∀ {y : List S.Colour} {t : List Λ}, P.IsPath (x ++ y) (s ++ t) → P.IsPath y t
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, hl, _, _, h => IsPath.of_append (Nat.succ.inj hl) h.1

/-- A path has antidominant weight. -/
theorem IsPath.total_nonpos : ∀ {x : List S.Colour} {s : List Λ}, P.IsPath x s →
    ∀ i, P.total x s i ≤ 0
  | [], [], _, _ => le_rfl
  | _ :: _, _ :: _, h, i => h.2.1 i
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

/-- The initial segments of a path of weight zero have dominant weights. -/
theorem IsPath.total_prefix_nonneg {x y : List S.Colour} {s t : List Λ} (hl : x.length = s.length)
    (h : P.IsPath (x ++ y) (s ++ t)) (i : I) (h0 : P.total (x ++ y) (s ++ t) i = 0) :
    0 ≤ P.total x s i := by
  have h1 := (h.of_append hl).total_nonpos i
  rw [total_append hl] at h0
  omega

/-- In a path of weight zero a flat label follows a segment of positive weight at its node. -/
theorem IsPath.total_prefix_pos {x y : List S.Colour} {c : S.Colour} {s t : List Λ} {l : Λ}
    (hl : x.length = s.length) (h : P.IsPath (x ++ c :: y) (s ++ l :: t)) (i : I)
    (hf : P.Flat c l i) (h0 : P.total (x ++ c :: y) (s ++ l :: t) i = 0) :
    0 < P.total x s i := by
  have h1 := (h.of_append hl).2.2 i hf
  have h2 := P.flat_wt c l i hf
  rw [total_append hl] at h0
  simp only [total] at h0
  omega

variable (P) (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)

omit [AddCommGroup L] in
include hq in
/-- The parameters of the nodes are no roots of unity. -/
theorem zpow_ne_one (C : CartanDatum I) (i : I) (m : ℤ) (hm : m ≠ 0) : (q ^ C.d i) ^ m ≠ 1 := by
  intro h
  have hd := C.d_pos i
  refine hq (C.d i * m.natAbs) (Nat.mul_ne_zero hd.ne' (by omega)) ?_
  rw [pow_mul]
  rcases Int.natAbs_eq m with e | e <;> rw [e] at h <;> simpa using h

include hq in
/-- Equal powers of the parameter of a node have equal exponents. -/
theorem eq_of_zpow_eq (i : I) {a b : ℤ}
    (h : (((q ^ C.d i) ^ a : Kˣ) : K) = (((q ^ C.d i) ^ b : Kˣ) : K)) : a = b := by
  by_contra hne
  refine zpow_ne_one hq C i (a - b) (sub_ne_zero.2 hne) ?_
  rw [zpow_sub, Units.ext h, mul_inv_cancel]

/-- The inverse torus acts on the labels by the opposite weights. -/
theorem coord_Kinv (c : S.Colour) (i : I) (x : (R.obj c).V) (l : Λ) :
    R.coord c ((R.obj c).ρ (Uq.K K q D (-D.root i)) x) l =
      ((((q ^ C.d i) ^ (-P.wt c l i) : Kˣ)) : K) * R.coord c x l := by
  have h := P.coord_K c i ((R.obj c).ρ (Uq.K K q D (-D.root i)) x) l
  rw [← Module.End.mul_apply, ← map_mul, Uq.K_mul_K_neg, map_one, Module.End.one_apply] at h
  rw [h, ← mul_assoc, ← Units.val_mul, zpow_neg, inv_mul_cancel, Units.val_one, one_mul]

/-- The slices of the image of a torus element. -/
theorem slices_K (c : S.Colour) (x : List S.Colour) (i : I)
    (z : (R.obj c).V ⊗[K] (tensorWord R.obj x).V) (l : Λ) :
    R.slices c (tensorWord R.obj x).V
        (Hopf.tensorRep (R.obj c).ρ (tensorWord R.obj x).ρ (Uq.K K q D (D.root i)) z) l =
      ((((q ^ C.d i) ^ P.wt c l i : Kˣ)) : K) •
        (tensorWord R.obj x).ρ (Uq.K K q D (D.root i)) (R.slices c (tensorWord R.obj x).V z l) := by
  rw [Hopf.tensorRep_apply]
  erw [((Uq.uniqueHopfAlgebra K q D).default.2.2.1 _).1]
  rw [Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply]
  erw [slices_map]
  have e : Finsupp.lapply l ∘ₗ R.coord c ∘ₗ (R.obj c).ρ (Uq.K K q D (D.root i)) =
      ((((q ^ C.d i) ^ P.wt c l i : Kˣ)) : K) • (Finsupp.lapply l ∘ₗ R.coord c) :=
    LinearMap.ext fun a => P.coord_K c i a l
  rw [e, TensorProduct.map_smul_left, LinearMap.smul_apply, map_smul, map_smul, lid_map_lapply]

/-- The slices of the image of a lowering operator. -/
theorem slices_F (c : S.Colour) (x : List S.Colour) (i : I)
    (z : (R.obj c).V ⊗[K] (tensorWord R.obj x).V) (l : Λ) :
    R.slices c (tensorWord R.obj x).V
        (Hopf.tensorRep (R.obj c).ρ (tensorWord R.obj x).ρ (Uq.F K q D i) z) l =
      TensorProduct.lid K _ (TensorProduct.map
          (Finsupp.lapply l ∘ₗ R.coord c ∘ₗ (R.obj c).ρ (Uq.F K q D i)) LinearMap.id z) +
        ((((q ^ C.d i) ^ (-P.wt c l i) : Kˣ)) : K) •
          (tensorWord R.obj x).ρ (Uq.F K q D i) (R.slices c (tensorWord R.obj x).V z l) := by
  rw [Hopf.tensorRep_apply]
  erw [((Uq.uniqueHopfAlgebra K q D).default.2.2.2 i).2.1]
  rw [map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_add,
    Module.endTensorEndAlgHom_apply, Module.endTensorEndAlgHom_apply, LinearMap.add_apply, map_add,
    Finsupp.add_apply]
  erw [slices_map, slices_map]
  have e : Finsupp.lapply l ∘ₗ R.coord c ∘ₗ (R.obj c).ρ (Uq.K K q D (-D.root i)) =
      ((((q ^ C.d i) ^ (-P.wt c l i) : Kˣ)) : K) • (Finsupp.lapply l ∘ₗ R.coord c) :=
    LinearMap.ext fun a => P.coord_Kinv c i a l
  rw [e, map_one, Module.End.one_apply, TensorProduct.map_smul_left, LinearMap.smul_apply,
    map_smul, map_smul, lid_map_lapply]

include hq in
/-- A nonzero vector of weight `μ` killed by the lowering operators has a nonzero coordinate at a
path of weight `μ`. -/
theorem exists_path : ∀ (x : List S.Colour) (a : (tensorWord R.obj x).V), a ≠ 0 →
    (∀ i, (tensorWord R.obj x).ρ (Uq.F K q D i) a = 0) → ∀ μ : I → ℤ,
    (∀ i, (tensorWord R.obj x).ρ (Uq.K K q D (D.root i)) a =
      ((((q ^ C.d i) ^ μ i : Kˣ)) : K) • a) →
    ∃ s, R.wordCoord x a s ≠ 0 ∧ P.IsPath x s ∧ ∀ i, P.total x s i = μ i
  | [], (a : K), ha, _, μ, hK => by
    refine ⟨[], by change Finsupp.single [] a [] ≠ 0; simp only [Finsupp.single_eq_same]; exact ha,
      trivial, fun i => ?_⟩
    have h : Coalgebra.counit (R := K) (Uq.K K q D (D.root i)) * a =
        ((((q ^ C.d i) ^ μ i : Kˣ)) : K) * a := hK i
    erw [((Uq.uniqueHopfAlgebra K q D).default.2.2.1 _).2.1] at h
    exact eq_of_zpow_eq hq i
      ((by rw [zpow_zero, Units.val_one]; exact mul_right_cancel₀ (b := a) ha h) :
        (((q ^ C.d i) ^ (0 : ℤ) : Kˣ) : K) = _)
  | c :: x, a, ha, hF, μ, hK => by
    classical
    obtain ⟨a, rfl⟩ : ∃ b : (R.obj c).V ⊗[K] (tensorWord R.obj x).V, b = a := ⟨a, rfl⟩
    have hF' : ∀ i, Hopf.tensorRep (R.obj c).ρ (tensorWord R.obj x).ρ (Uq.F K q D i) a = 0 := hF
    have hK' : ∀ i, Hopf.tensorRep (R.obj c).ρ (tensorWord R.obj x).ρ (Uq.K K q D (D.root i)) a =
      ((((q ^ C.d i) ^ μ i : Kˣ)) : K) • a := hK
    have hex : ∃ r l, P.rank c l = r ∧ R.slices c (tensorWord R.obj x).V a l ≠ 0 := by
      by_contra hne
      push Not at hne
      refine ha (R.wordCoord_injective (c :: x) (Finsupp.ext fun s => ?_))
      rw [map_zero, Finsupp.zero_apply]
      cases s with
      | nil => exact wordCoord_cons_nil c x a
      | cons l s =>
        refine (wordCoord_cons_apply c x a l s).trans ?_
        rw [hne _ l rfl, map_zero, Finsupp.zero_apply]
    obtain ⟨l, hl, hne⟩ := Nat.find_spec hex
    have hlow : ∀ m, P.rank c m < P.rank c l → R.slices c (tensorWord R.obj x).V a m = 0 := by
      intro m hm
      by_contra h
      exact Nat.find_min hex (hl ▸ hm) ⟨m, rfl, h⟩
    set y := R.slices c (tensorWord R.obj x).V a l with hy
    have hFy : ∀ i, (tensorWord R.obj x).ρ (Uq.F K q D i) y = 0 := by
      intro i
      have h := P.slices_F c x i a l
      rw [hF' i, map_zero, Finsupp.zero_apply, lid_map_eq_zero c _ (fun m => P.rank c m < P.rank c l)
        (fun v hv => P.coord_F c i v l hv) a hlow, zero_add] at h
      exact (smul_eq_zero.1 h.symm).resolve_left (Units.ne_zero _)
    have hKy : ∀ m i, (tensorWord R.obj x).ρ (Uq.K K q D (D.root i))
        (R.slices c (tensorWord R.obj x).V a m) =
          ((((q ^ C.d i) ^ (μ i - P.wt c m i) : Kˣ)) : K) •
            R.slices c (tensorWord R.obj x).V a m := by
      intro m i
      have h := P.slices_K c x i a m
      rw [hK' i, map_smul, Finsupp.smul_apply] at h
      rw [zpow_sub, Units.val_mul, mul_comm, mul_smul, h, smul_smul, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, one_smul]
    obtain ⟨s, hs, hp, ht⟩ := exists_path x y hne hFy (fun i => μ i - P.wt c l i) (hKy l)
    have hμ : ∀ i, μ i ≤ 0 := by
      intro i
      by_contra h
      exact ha ((Uq.isQuantumSl2Triple_algHom (tensorWord R.obj (c :: x)).ρ i).eq_zero_of_F_of_pos
        (zpow_ne_one hq C i) (lt_of_not_ge h) (hK i) (hF i))
    refine ⟨l :: s, fun h => hs ((wordCoord_cons_apply c x a l s).symm.trans h), ⟨hp, fun i => ?_, fun i hf => ?_⟩, fun i => ?_⟩
    · rw [ht i]
      linarith [hμ i]
    · have h0 := P.flat_wt c l i hf
      rw [ht i, h0, sub_zero]
      refine lt_of_le_of_ne (hμ i) fun hμi => hne ?_
      obtain ⟨l', b, hb, hmove⟩ := P.flat_move c l i hf
      have hok : M.ok c l := not_not.1 fun h => hne (slices_eq_zero_of_not_ok c a h)
      obtain ⟨v, hv⟩ : Finsupp.single l (1 : K) ∈ LinearMap.range (R.coord c) :=
        R.range_coord c ▸ Finsupp.single_mem_supported K 1 hok
      have hwt : P.wt c l' i = -2 := by
        have hFv : R.coord c ((R.obj c).ρ (Uq.F K q D i) v) l' = b := by
          rw [hmove v fun m hm => ?_, hv, Finsupp.single_eq_same, mul_one]
          rw [hv, Finsupp.single_eq_of_ne]
          rintro rfl
          exact lt_irrefl _ hm
        have hKv : (R.obj c).ρ (Uq.K K q D (D.root i)) v =
            ((((q ^ C.d i) ^ (0 : ℤ) : Kˣ)) : K) • v := by
          refine R.coord_injective c (Finsupp.ext fun m => ?_)
          rw [P.coord_K, map_smul, hv, Finsupp.smul_apply, smul_eq_mul]
          by_cases hm : m = l
          · subst hm; rw [h0]
          · simp [Finsupp.single_eq_of_ne hm]
        have h := congrArg (fun w => R.coord c w l')
          ((Uq.isQuantumSl2Triple_algHom (R.obj c).ρ i).K_apply_F_apply 0 v hKv)
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, P.coord_K, hFv] at h
        exact eq_of_zpow_eq hq i (mul_right_cancel₀ hb h)
      have h := P.slices_F c x i a l'
      have hl' : TensorProduct.lid K _ (TensorProduct.map
          (Finsupp.lapply l' ∘ₗ R.coord c ∘ₗ (R.obj c).ρ (Uq.F K q D i)) LinearMap.id a) =
          b • y := by
        have hz := lid_map_eq_zero c (Finsupp.lapply l' ∘ₗ R.coord c ∘ₗ
            (R.obj c).ρ (Uq.F K q D i) + (-b) • (Finsupp.lapply l ∘ₗ R.coord c))
          (fun m => P.rank c m < P.rank c l)
          (fun v hv => by simp [hmove v hv]) a hlow
        rw [TensorProduct.map_add_left, TensorProduct.map_smul_left,
          LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, lid_map_lapply, neg_smul,
          ← sub_eq_add_neg, sub_eq_zero] at hz
        exact hz
      rw [hF' i, map_zero, Finsupp.zero_apply, hl'] at h
      have hy2 : (tensorWord R.obj x).ρ (Uq.F K q D i)
          (R.slices c (tensorWord R.obj x).V a l') =
          (-(b * ((((q ^ C.d i) ^ P.wt c l' i : Kˣ)) : K))) • y := by
        have h' := (eq_neg_of_add_eq_zero_right h.symm)
        rw [zpow_neg, Units.val_inv_eq_inv_val, inv_smul_eq_iff₀ (Units.ne_zero _)] at h'
        rw [h', smul_neg, smul_smul, neg_smul, mul_comm]
      have h2 := (Uq.isQuantumSl2Triple_algHom (tensorWord R.obj x).ρ i)
        |>.F_apply_eq_zero_of_weight_two (zpow_ne_one hq C i)
          (y := R.slices c (tensorWord R.obj x).V a l')
          (by rw [hKy l' i, hwt, hμi]; rfl) (by rw [hy2, map_smul, hFy i, smul_zero])
      rw [hy2, smul_eq_zero] at h2
      exact h2.resolve_left (neg_ne_zero.2 (mul_ne_zero hb (Units.ne_zero _)))
    · simp only [total, ht i]
      ring

include hq in
/-- A nonzero invariant has a nonzero coordinate at a path of weight zero. -/
theorem exists_path_of_invariant {x : List S.Colour}
    (φ : 𝟙_ (Hopf.FDRep K (Uq K q D)) ⟶ tensorWord R.obj x) (hφ : φ ≠ 0) :
    ∃ s, R.wordCoord x (φ.1 (1 : K)) s ≠ 0 ∧ P.IsPath x s ∧ ∀ i, P.total x s i = 0 := by
  have hH := (Uq.uniqueHopfAlgebra K q D).default.2.2
  have hmove : ∀ u, (tensorWord R.obj x).ρ u (φ.1 (1 : K)) =
      Coalgebra.counit (R := K) u • φ.1 (1 : K) := fun u => by
    rw [← map_smul]
    exact (LinearMap.congr_fun (φ.2 u) (1 : K)).symm
  refine P.exists_path hq x _ (fun h => hφ ?_) (fun i => ?_) (fun _ => 0) (fun i => ?_)
  · refine Hopf.FDRep.hom_ext (LinearMap.ext fun (r : K) => ?_)
    rw [← mul_one r]
    change φ.1 (r • (1 : K)) = 0
    rw [map_smul, h, smul_zero]
  · rw [hmove]
    erw [(hH.2 i).2.2.2.1]
    rw [zero_smul]
  · rw [hmove]
    erw [(hH.1 _).2.1]
    rw [zpow_zero, Units.val_one]

include hq in
/-- An invariant whose coordinates vanish at all paths of weight zero is zero. -/
theorem eq_zero_of_paths {x : List S.Colour}
    (φ : 𝟙_ (Hopf.FDRep K (Uq K q D)) ⟶ tensorWord R.obj x)
    (h : ∀ s, P.IsPath x s → (∀ i, P.total x s i = 0) → R.wordCoord x (φ.1 (1 : K)) s = 0) :
    φ = 0 := by
  by_contra hφ
  obtain ⟨s, hs, hp, ht⟩ := P.exists_path_of_invariant hq φ hφ
  exact hs (h s hp ht)

end PathData

end Skein.StrandRealization
