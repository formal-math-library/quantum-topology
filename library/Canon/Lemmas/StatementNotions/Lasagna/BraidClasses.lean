/-
Geometric braids of the strands of a cable as elements of braid groups.
-/
import Canon.Braid.Perm
import Canon.Lemmas.ConfigurationSpace.Monodromy
import Canon.Lemmas.ConfigurationSpace.StandardLoops
import Canon.Lemmas.Lasagna.CableBraid.Reduction.ComponentLoops

/-!
# The braid classes of a cable

The strands of one component stand on the diameter of the disc, so a geometric braid of a cable
gives for every component a loop of unordered configurations of `k⁻ + k⁺` points of the plane, an
element of the braid group on as many strands.  Two geometric braids have the same elements exactly
when they are homotopic, the elements are those whose permutations keep the directions, and braids
run one after the other give the products.

## Main definitions and results

* `StatementNotions.BraidClasses.placePerm`: the permutation of the places of one component.
* `StatementNotions.BraidClasses.classValue`: the elements of the braid groups.
-/

open Metric Set Function Lasagna
open Braid (BraidGroup)
open ConfigurationSpace (natTuple)

noncomputable section

namespace StatementNotions.BraidClasses

variable {m : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)} {σ τ : CablePerm k} {γ : Strand k → ℝ → ℂ}

theorem fst_onStrands (σ : CablePerm k) (a : Strand k) : (σ.onStrands a).1 = a.1 := by
  obtain ⟨i, j | j⟩ := a <;> rfl

/-- The permutation of the places of one component on the diameter. -/
def placePerm (σ : CablePerm k) (l : Fin m) : Equiv.Perm (Fin (k.2 l + k.1 l)) where
  toFun i := ⟨(σ.onStrands (Strand.atRank l i)).rank,
    Strand.rank_lt ((fst_onStrands _ _).trans (Strand.fst_atRank l i))⟩
  invFun i := ⟨(σ⁻¹.onStrands (Strand.atRank l i)).rank,
    Strand.rank_lt ((fst_onStrands _ _).trans (Strand.fst_atRank l i))⟩
  left_inv i := Fin.ext (by
    dsimp only
    rw [Strand.atRank_rank ((fst_onStrands _ _).trans (Strand.fst_atRank l i)),
      ← CablePerm.onStrands_mul, inv_mul_cancel, CablePerm.onStrands_one, Strand.rank_atRank])
  right_inv i := Fin.ext (by
    dsimp only
    rw [Strand.atRank_rank ((fst_onStrands _ _).trans (Strand.fst_atRank l i)),
      ← CablePerm.onStrands_mul, mul_inv_cancel, CablePerm.onStrands_one, Strand.rank_atRank])

theorem atRank_placePerm (σ : CablePerm k) (l : Fin m) (i : Fin (k.2 l + k.1 l)) :
    Strand.atRank l (placePerm σ l i) = σ.onStrands (Strand.atRank l i) :=
  Strand.atRank_rank ((fst_onStrands _ _).trans (Strand.fst_atRank l i))

theorem componentRead_conf' (σ : CablePerm k) (l : Fin m) :
    componentRead l σ.conf =
      UnorderedConfigurationSpace.permute (placePerm σ l) (natTuple (k.2 l + k.1 l)) := by
  refine Subtype.ext (funext fun i => ?_)
  have h := congrFun (congrArg Subtype.val (componentRead_conf (k := k) l)) (placePerm σ l i)
  refine Eq.trans ?_ h
  show discUnplace _ (σ.onStrands (Strand.atRank l i)).point =
    discUnplace _ ((1 : CablePerm k).onStrands (Strand.atRank l (placePerm σ l i))).point
  rw [CablePerm.onStrands_one, atRank_placePerm]

/-- Forgetting the order of configurations in the plane. -/
abbrev forget (n : ℕ) :
    C(TopCat.configurationSpace (Fin n) ℂ, UnorderedConfigurationSpace (Fin n) ℂ) :=
  UnorderedConfigurationSpace.mkC

theorem forget_componentRead_conf (σ : CablePerm k) (l : Fin m) :
    forget _ (componentRead l σ.conf) = forget _ (natTuple (k.2 l + k.1 l)) := by
  rw [componentRead_conf']
  exact UnorderedConfigurationSpace.mk_permute _ _

/-- The fundamental group of the unordered configurations of the places of one component. -/
abbrev Loops (n : ℕ) : Type :=
  FundamentalGroup (UnorderedConfigurationSpace (Fin n) ℂ) (forget n (natTuple n))

/-- The loop of unordered configurations in the plane of the strands of one component. -/
def planeLoop (l : Fin m) (q : Path.Homotopic.Quotient (1 : CablePerm k).conf σ.conf) :
    Loops (k.2 l + k.1 l) :=
  FundamentalGroup.fromPath (((q.map (componentRead l)).map (forget _)).cast
    (forget_componentRead_conf 1 l).symm (forget_componentRead_conf σ l).symm)

/-- Two braid classes run one after the other. -/
def stackClass (q : Path.Homotopic.Quotient (1 : CablePerm k).conf σ.conf)
    (r : Path.Homotopic.Quotient (1 : CablePerm k).conf τ.conf) :
    Path.Homotopic.Quotient (1 : CablePerm k).conf (τ * σ).conf :=
  q.trans ((r.map (confRelabel σ)).cast (confRelabel_one_conf σ) (confRelabel_conf σ τ).symm)

theorem forget_componentRead_confRelabel (σ : CablePerm k) (l : Fin m)
    (Q : strandConfigurations k) :
    forget _ (componentRead l (confRelabel σ Q)) = forget _ (componentRead l Q) := by
  refine Eq.trans (congrArg _ ?_)
    (UnorderedConfigurationSpace.mk_permute (placePerm σ l) (componentRead l Q))
  refine Subtype.ext (funext fun i => ?_)
  show discUnplace _ (Q.1 (σ.onStrands (Strand.atRank l i))) =
    discUnplace _ (Q.1 (Strand.atRank l (placePerm σ l i)))
  rw [atRank_placePerm]

/-- The loops of braids run one after the other. -/
theorem planeLoop_stackClass (l : Fin m)
    (q : Path.Homotopic.Quotient (1 : CablePerm k).conf σ.conf)
    (r : Path.Homotopic.Quotient (1 : CablePerm k).conf τ.conf) :
    planeLoop l (stackClass q r) = planeLoop l r * planeLoop l q := by
  induction q using Path.Homotopic.Quotient.ind with
  | mk p =>
  induction r using Path.Homotopic.Quotient.ind with
  | mk p' =>
  rw [FundamentalGroup.mul_def]
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun u => ?_))
  show forget _ (componentRead l ((p.trans ((p'.map (confRelabel σ).continuous).cast
    (confRelabel_one_conf σ) (confRelabel_conf σ τ).symm)) u)) = _
  simp only [Path.trans_apply]
  split_ifs
  · rfl
  · exact forget_componentRead_confRelabel σ l _

/-- **The braid group as the group of loops**, the left factor run first: a loop that is covered
by a path from `1, …, n` to these places permuted by `g` is a braid with the permutation `g⁻¹`. -/
theorem exists_braidEquiv (n : ℕ) :
    ∃ φ : BraidGroup n ≃* (Loops n)ᵐᵒᵖ, ∀ (b : BraidGroup n) (g : Equiv.Perm (Fin n))
      (γ : Path (forget n (natTuple n)) (forget n (natTuple n)))
      (δ : C(unitInterval, TopCat.configurationSpace (Fin n) ℂ)),
      (φ b).unop = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) →
      δ 0 = natTuple n → (∀ t, forget n (δ t) = γ t) →
      δ 1 = UnorderedConfigurationSpace.permute g (natTuple n) →
      BraidGroup.toPerm n b = g⁻¹ := by
  obtain ⟨φ, hφ, -, hhalf⟩ := ConfigurationSpace.exists_hom_bijective_natTuple n
  obtain ⟨P, hP, -, -⟩ := UnorderedConfigurationSpace.exists_monodromy_hom (natTuple n)
  let f : BraidGroup n →* Equiv.Perm (Fin n) :=
    { toFun := fun b => (P (φ b).unop)⁻¹
      map_one' := (congrArg (fun x : (Loops n)ᵐᵒᵖ => (P x.unop)⁻¹) (map_one φ)).trans
        (inv_eq_one.2 (map_one P))
      map_mul' := fun a b => (congrArg (fun x : (Loops n)ᵐᵒᵖ => (P x.unop)⁻¹)
        (map_mul φ a b)).trans ((congrArg _ (map_mul P _ _)).trans (mul_inv_rev _ _)) }
  have hf : f = BraidGroup.toPerm n := by
    refine BraidGroup.hom_ext fun i => ?_
    let Γ : Path (forget n (natTuple n)) (forget n (natTuple n)) :=
      ((lineHalfTurn i).map (forget n).continuous).cast rfl (mkMap_swapLabels i _).symm
    have hΓ := hhalf i Γ fun t => ⟨lineTurn i t, rfl, fun c => by
      show exchangePoint linePlaces (lineFst i) (lineSnd i) (circlePlace t) c =
        ConfigurationSpace.halfTurnPoint i c t
      simp only [exchangePoint, ConfigurationSpace.halfTurnPoint, linePlaces, lineFst, lineSnd,
        circlePlace, Fin.ext_iff]
      split_ifs with h h' <;> push_cast <;> ring⟩
    have h := hP Γ ⟨lineHalfTurn i, (lineHalfTurn i).continuous⟩ (lineHalfTurn i).source
      fun _ => rfl
    have e : P (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Γ)) =
        Equiv.swap (lineFst i) (lineSnd i) :=
      UnorderedConfigurationSpace.permute_left_injective (natTuple n)
        (h.symm.trans (lineHalfTurn i).target)
    show (P (φ (BraidGroup.σ i)).unop)⁻¹ = _
    rw [hΓ, MulOpposite.unop_op, e, Equiv.swap_inv, BraidGroup.toPerm_σ]
    rfl
  refine ⟨MulEquiv.ofBijective φ hφ, fun b g γ δ hγ h0 hδ h1 => ?_⟩
  rw [← hf]
  show (P (φ b).unop)⁻¹ = g⁻¹
  rw [show (φ b).unop = _ from hγ]
  exact congrArg _ (UnorderedConfigurationSpace.permute_left_injective (natTuple n)
    ((hP γ δ h0 hδ).symm.trans h1))

/-- Configurations of the places of all components as one of the strands. -/
def assemble : C((l : Fin m) → TopCat.configurationSpace (Fin (k.2 l + k.1 l)) ℂ,
    strandConfigurations k) :=
  ⟨fun w => ⟨fun a => discPlace (k.2 a.1) ((w a.1).1 ⟨a.rank, Strand.rank_lt rfl⟩),
      fun a => norm_discPlace_lt_one _ _, fun a b hi h => by
        obtain ⟨l, x⟩ := a
        obtain ⟨l', y⟩ := b
        obtain rfl : l = l' := hi
        exact (Strand.atRank_rank (a := ⟨l, x⟩) rfl).symm.trans
          ((congrArg (Strand.atRank l) ((w l).2 (injective_discPlace _ h))).trans
            (Strand.atRank_rank (a := ⟨l, y⟩) rfl))⟩,
    Continuous.subtype_mk (continuous_pi fun a => (continuous_discPlace _).comp
      ((UnorderedConfigurationSpace.continuous_entry _).comp (continuous_apply a.1))) _⟩

theorem componentRead_assemble (l : Fin m)
    (w : (l : Fin m) → TopCat.configurationSpace (Fin (k.2 l + k.1 l)) ℂ) :
    componentRead l (assemble w) = w l := by
  refine Subtype.ext (funext fun i => ?_)
  have key : ∀ a : Strand k, ∀ h : a.1 = l,
      discUnplace (k.2 l) (discPlace (k.2 a.1) ((w a.1).1 ⟨a.rank, Strand.rank_lt rfl⟩)) =
        (w l).1 ⟨a.rank, Strand.rank_lt h⟩ := by
    rintro a rfl
    exact discUnplace_discPlace _ _
  refine (key _ (Strand.fst_atRank l i)).trans (congrArg _ (Fin.ext ?_))
  exact Strand.rank_atRank l i

theorem assemble_componentRead (Q : strandConfigurations k) :
    assemble (fun l => componentRead l Q) = Q := by
  refine Subtype.ext (funext fun a => ?_)
  show discPlace _ (discUnplace _ (Q.1 (Strand.atRank a.1 ⟨a.rank, _⟩))) = Q.1 a
  rw [Strand.atRank_rank rfl, discPlace_discUnplace _ (Q.2.1 a)]

/-- A braid class is determined by the classes of the paths of the single components. -/
theorem class_ext {q r : Path.Homotopic.Quotient (1 : CablePerm k).conf σ.conf}
    (h : ∀ l, q.map (componentRead l) = r.map (componentRead l)) : q = r := by
  have key : ∀ q : Path.Homotopic.Quotient (1 : CablePerm k).conf σ.conf,
      q = ((Path.Homotopic.pi fun l => q.map (componentRead l)).map assemble).cast
        (assemble_componentRead _).symm (assemble_componentRead _).symm := fun q => by
    induction q using Path.Homotopic.Quotient.ind with
    | mk p =>
      have e := Path.Homotopic.pi_lift fun l : Fin m => p.map (componentRead (k := k) l).continuous
      refine Eq.trans ?_ (congrArg (fun z => (Path.Homotopic.Quotient.map z assemble).cast
        (assemble_componentRead _).symm (assemble_componentRead _).symm) e.symm)
      exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun u =>
        (assemble_componentRead (p u)).symm))
  rw [key q, key r, funext h]

/-- The braid group as the group of loops at `1, …, n`. -/
def braidEquiv (n : ℕ) : BraidGroup n ≃* (Loops n)ᵐᵒᵖ :=
  (exists_braidEquiv n).choose

/-- The element of the braid group of the strands of one component given by a braid class. -/
def classValue (l : Fin m) (q : Path.Homotopic.Quotient (1 : CablePerm k).conf σ.conf) :
    BraidGroup (k.2 l + k.1 l) :=
  (braidEquiv _).symm (MulOpposite.op (planeLoop l q))

theorem classValue_stackClass (l : Fin m)
    (q : Path.Homotopic.Quotient (1 : CablePerm k).conf σ.conf)
    (r : Path.Homotopic.Quotient (1 : CablePerm k).conf τ.conf) :
    classValue l (stackClass q r) = classValue l q * classValue l r := by
  rw [classValue, planeLoop_stackClass, MulOpposite.op_mul, map_mul]
  rfl

theorem toPerm_classValue (l : Fin m)
    (q : Path.Homotopic.Quotient (1 : CablePerm k).conf σ.conf) :
    BraidGroup.toPerm _ (classValue l q) = (placePerm σ l)⁻¹ := by
  induction q using Path.Homotopic.Quotient.ind with
  | mk p =>
    let δ : C(unitInterval, TopCat.configurationSpace (Fin (k.2 l + k.1 l)) ℂ) :=
      (componentRead l).comp p.toContinuousMap
    let γ : Path (forget _ (natTuple (k.2 l + k.1 l))) (forget _ (natTuple (k.2 l + k.1 l))) :=
      ((p.map (componentRead l).continuous).map (forget _).continuous).cast
        (forget_componentRead_conf 1 l).symm (forget_componentRead_conf σ l).symm
    refine (exists_braidEquiv _).choose_spec _ (placePerm σ l) γ δ ?_ ?_ (fun _ => rfl) ?_
    · exact congrArg MulOpposite.unop (MulEquiv.apply_symm_apply (braidEquiv _) _)
    · exact (congrArg (componentRead l) p.source).trans (componentRead_conf l)
    · exact (congrArg (componentRead l) p.target).trans (componentRead_conf' σ l)

theorem placePerm_lt (σ : CablePerm k) {l : Fin m} {i : Fin (k.2 l + k.1 l)}
    (hi : (i : ℕ) < k.2 l) : (placePerm σ l i : ℕ) < k.2 l := by
  show (σ.onStrands (Strand.atRank l i)).rank < k.2 l
  rw [Strand.atRank, dif_pos hi]
  have := (((σ l).2 ⟨k.2 l - 1 - i, by omega⟩)).2
  show k.2 l - 1 - ((σ l).2 ⟨k.2 l - 1 - i, by omega⟩).val < k.2 l
  omega

/-- The element of a braid class keeps the directions. -/
theorem toPerm_classValue_lt {l : Fin m}
    (q : Path.Homotopic.Quotient (1 : CablePerm k).conf σ.conf) {i : Fin (k.2 l + k.1 l)}
    (hi : (i : ℕ) < k.2 l) : (BraidGroup.toPerm _ (classValue l q) i : ℕ) < k.2 l := by
  rw [toPerm_classValue]
  exact Equiv.Perm.perm_symm_mapsTo_of_mapsTo (placePerm σ l)
    (s := {i : Fin (k.2 l + k.1 l) | (i : ℕ) < k.2 l}) (fun i hi => placePerm_lt σ hi) hi

theorem placePerm_injective (h : ∀ l, placePerm σ l = placePerm τ l) : σ = τ := by
  have h' : ∀ a : Strand k, σ.onStrands a = τ.onStrands a := fun a => by
    have e := congrArg (fun π => Strand.atRank a.1 (π ⟨a.rank, Strand.rank_lt rfl⟩)) (h a.1)
    simpa only [atRank_placePerm, Strand.atRank_rank (a := a) rfl] using e
  funext l
  refine Prod.ext (Equiv.ext fun j => ?_) (Equiv.ext fun j => ?_)
  · have e := h' ⟨l, Sum.inl j⟩
    simpa [CablePerm.onStrands] using e
  · have e := h' ⟨l, Sum.inr j⟩
    simpa [CablePerm.onStrands] using e

/-- Braid classes with equal elements of the braid groups are equal. -/
theorem class_eq {q r : Path.Homotopic.Quotient (1 : CablePerm k).conf σ.conf}
    (h : ∀ l, classValue l q = classValue l r) : q = r := by
  refine class_ext fun l => ?_
  refine (UnorderedConfigurationSpace.isCoveringMap_mk (ι := Fin (k.2 l + k.1 l))
    (M := ℂ)).injective_path_homotopic_map _ _ ?_
  have e : planeLoop l q = planeLoop l r :=
    MulOpposite.op_injective ((braidEquiv _).symm.injective (h l))
  have e' := congrArg (fun z => (FundamentalGroup.toPath z).cast
    (forget_componentRead_conf 1 l) (forget_componentRead_conf σ l)) e
  simpa only [planeLoop, FundamentalGroup.toPath, FundamentalGroup.fromPath,
    Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl] using e'

/-- The permutations of the places that keep the directions are those of the parallels. -/
theorem exists_placePerm (P : ∀ l, Equiv.Perm (Fin (k.2 l + k.1 l)))
    (hP : ∀ l (i : Fin (k.2 l + k.1 l)), (i : ℕ) < k.2 l → (P l i : ℕ) < k.2 l) :
    ∃ σ : CablePerm k, ∀ l, placePerm σ l = P l := by
  let e : ∀ l, Fin (k.1 l) ⊕ Fin (k.2 l) → Fin (k.2 l + k.1 l) := fun l x =>
    ⟨Strand.rank (⟨l, x⟩ : Strand k), Strand.rank_lt rfl⟩
  have he : ∀ l x, Strand.atRank l (e l x) = ⟨l, x⟩ := fun l x => Strand.atRank_rank rfl
  have hr : ∀ l x, (e l x : ℕ) < k.2 l ↔ x ∈ range Sum.inr := fun l x => by
    rcases x with j | j
    · simp [e, Strand.rank]
    · simp only [e, Strand.rank, Sum.elim_inr, mem_range, exists_apply_eq_apply, iff_true]
      have := j.2
      omega
  have hb : ∀ l, Bijective (e l) := fun l => by
    refine ⟨fun x y h => ?_, fun i => ?_⟩
    · have h' := (he l x).symm.trans ((congrArg (Strand.atRank l) h).trans (he l y))
      simpa using h'
    · have h : ∀ a : Strand k, a.1 = l → ∃ x, a = ⟨l, x⟩ := by
        rintro ⟨l', x⟩ rfl
        exact ⟨x, rfl⟩
      obtain ⟨x, hx⟩ := h _ (Strand.fst_atRank l i)
      refine ⟨x, Fin.ext ?_⟩
      show Strand.rank (⟨l, x⟩ : Strand k) = i
      rw [← hx, Strand.rank_atRank]
  let E := fun l => Equiv.ofBijective (e l) (hb l)
  choose s hs using fun l => MonoidHom.mem_range.1
    (Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
      (σ := ((E l).trans (P l)).trans (E l).symm)
      ((Equiv.Perm.perm_mapsTo_inl_iff_mapsTo_inr _).2 fun x hx => (hr l _).1 (by
        show ((E l) ((E l).symm (P l (e l x))) : ℕ) < k.2 l
        rw [Equiv.apply_symm_apply]
        exact hP l _ ((hr l x).2 hx))))
  refine ⟨s, fun l => Equiv.ext fun i => Fin.ext ?_⟩
  obtain ⟨x, rfl⟩ := (hb l).2 i
  show (CablePerm.onStrands s (Strand.atRank l (e l x))).rank = _
  rw [he]
  have h : Equiv.sumCongr (s l).1 (s l).2 x = (E l).symm (P l (e l x)) :=
    congrFun (congrArg DFunLike.coe (hs l)) x
  show ((e l (Equiv.sumCongr (s l).1 (s l).2 x) : Fin _) : ℕ) = _
  rw [h]
  exact congrArg Fin.val ((E l).apply_symm_apply _)

/-- Every family of elements of the braid groups whose permutations keep the directions comes from
a braid class. -/
theorem exists_class (β : ∀ l, BraidGroup (k.2 l + k.1 l))
    (hβ : ∀ l (i : Fin (k.2 l + k.1 l)), (i : ℕ) < k.2 l →
      (BraidGroup.toPerm _ (β l) i : ℕ) < k.2 l) :
    ∃ (σ : CablePerm k) (q : Path.Homotopic.Quotient (1 : CablePerm k).conf σ.conf),
      ∀ l, classValue l q = β l := by
  have hrep : ∀ l, ∃ γ : Path (forget _ (natTuple (k.2 l + k.1 l))) (forget _ (natTuple _)),
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = (braidEquiv _ (β l)).unop :=
    fun l => Quotient.exists_rep _
  choose γ hγ using hrep
  have cov := fun l => UnorderedConfigurationSpace.isCoveringMap_mk (ι := Fin (k.2 l + k.1 l))
    (M := ℂ)
  choose δ hδ hδ0 using fun l => (cov l).exists_path_lifts (γ l).toContinuousMap
    (natTuple (k.2 l + k.1 l)) (γ l).source
  have hend : ∀ l, ∃ g : Equiv.Perm (Fin (k.2 l + k.1 l)),
      δ l 1 = UnorderedConfigurationSpace.permute g (natTuple _) := fun l => by
    obtain ⟨g, hg⟩ := UnorderedConfigurationSpace.mk_eq_mk_iff.1
      (show UnorderedConfigurationSpace.mk (natTuple _) = UnorderedConfigurationSpace.mk (δ l 1)
        from ((congrFun (hδ l) 1).trans (γ l).target).symm)
    exact ⟨g, Subtype.ext hg⟩
  choose g hg using hend
  have hperm : ∀ l, BraidGroup.toPerm _ (β l) = (g l)⁻¹ := fun l =>
    (exists_braidEquiv _).choose_spec _ (g l) (γ l) (δ l) (hγ l).symm (hδ0 l)
      (fun t => congrFun (hδ l) t) (hg l)
  have hfin : ∀ l (i : Fin (k.2 l + k.1 l)), (i : ℕ) < k.2 l → (g l i : ℕ) < k.2 l :=
    fun l i hi => by
      have h := Equiv.Perm.perm_symm_mapsTo_of_mapsTo (BraidGroup.toPerm _ (β l))
        (s := {i : Fin (k.2 l + k.1 l) | (i : ℕ) < k.2 l}) (fun i hi => hβ l i hi) hi
      rw [hperm l] at h
      exact h
  obtain ⟨σ, hσ⟩ := exists_placePerm g hfin
  let p : Path (1 : CablePerm k).conf σ.conf :=
    { toFun := fun u => assemble fun l => δ l u
      continuous_toFun := assemble.continuous.comp (continuous_pi fun l => (δ l).continuous)
      source' := by
        rw [← assemble_componentRead (1 : CablePerm k).conf]
        exact congrArg assemble (funext fun l => (hδ0 l).trans (componentRead_conf l).symm)
      target' := by
        rw [← assemble_componentRead σ.conf]
        exact congrArg assemble (funext fun l => (hg l).trans
          ((componentRead_conf' σ l).trans (by rw [hσ])).symm) }
  refine ⟨σ, Path.Homotopic.Quotient.mk p, fun l => (braidEquiv _).symm_apply_eq.2
    (MulOpposite.unop_injective (Eq.trans ?_ (hγ l)))⟩
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun u => ?_))
  show forget _ (componentRead l (assemble fun l => δ l u)) = γ l u
  rw [componentRead_assemble]
  exact congrFun (hδ l) u

/-- The class of a geometric braid. -/
def braidClass (b : CableBraid k) : Path.Homotopic.Quotient (1 : CablePerm k).conf b.perm.conf :=
  Path.Homotopic.Quotient.mk b.isBraidPath.toPath

theorem onStrands_injective (h : ∀ a : Strand k, (σ.onStrands a).point = (τ.onStrands a).point) :
    σ = τ := by
  have h' : ∀ a : Strand k, σ.onStrands a = τ.onStrands a := fun a =>
    Strand.point_injective ((fst_onStrands σ a).trans (fst_onStrands τ a).symm) (h a)
  exact placePerm_injective fun l => Equiv.ext fun i => Fin.ext (congrArg Strand.rank (h' _))

/-- The places of a braid that runs through `b` and then through `b'`, at the times `θ`. -/
def runPath (b b' : CableBraid k) (θ : ℝ → ℝ) (a : Strand k) (ρ : ℝ) : ℂ :=
  if θ ρ ≤ 1 then b.path a (θ ρ) else b'.path (b.perm.onStrands a) (θ ρ - 1 / 2)

variable {b b' c : CableBraid k} {θ : ℝ → ℝ}

theorem perm_of_runPath (h1 : θ 1 = 3 / 2) (h : ∀ a, c.path a 1 = runPath b b' θ a 1) :
    c.perm = b'.perm * b.perm := by
  refine onStrands_injective fun a => ?_
  rw [← (c.isBraidPath.2.1 a).2, h a, runPath, h1, if_neg (by norm_num), CablePerm.onStrands_mul,
    ← (b'.isBraidPath.2.1 _).2]
  norm_num

/-- Braids run one after the other give the product. -/
theorem classValue_of_runPath (hθ : Continuous θ) (h0 : θ (1 / 2) = 1 / 2) (h1 : θ 1 = 3 / 2)
    (hm : ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, θ ρ ∈ Icc (1 / 2 : ℝ) (3 / 2))
    (h : ∀ a, ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, c.path a ρ = runPath b b' θ a ρ) (l : Fin m) :
    classValue l (braidClass c) = classValue l (braidClass b) * classValue l (braidClass b') := by
  have hp : c.perm = b'.perm * b.perm :=
    perm_of_runPath h1 fun a => h a 1 ⟨by norm_num, le_rfl⟩
  rw [← classValue_stackClass]
  obtain ⟨σ, γ, hγ⟩ := c
  subst hp
  refine congrArg (classValue l) ?_
  let φ : unitInterval → unitInterval := fun u =>
    ⟨θ ((1 + u) / 2) - 1 / 2, by
      have := hm ((1 + u) / 2) ⟨by linarith [u.2.1], by linarith [u.2.2]⟩
      exact ⟨by linarith [this.1], by linarith [this.2]⟩⟩
  have hφ : Continuous φ := Continuous.subtype_mk ((hθ.comp ((continuous_const.add
    continuous_subtype_val).div_const 2)).sub continuous_const) _
  have hφ0 : φ 0 = 0 := Subtype.ext (by
    show θ ((1 + (0 : ℝ)) / 2) - 1 / 2 = 0
    rw [add_zero, h0, sub_self])
  have hφ1 : φ 1 = 1 := Subtype.ext (by
    show θ ((1 + (1 : ℝ)) / 2) - 1 / 2 = 1
    rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, h1]
    norm_num)
  let P := b.isBraidPath.toPath.trans ((b'.isBraidPath.toPath.map
    (confRelabel b.perm).continuous).cast (confRelabel_one_conf b.perm)
      (confRelabel_conf b.perm b'.perm).symm)
  have hP : hγ.toPath = P.reparam φ hφ hφ0 hφ1 := Path.ext (funext fun u => Subtype.ext
    (funext fun a => by
      have hu : (1 + (u : ℝ)) / 2 ∈ Icc (1 / 2 : ℝ) 1 :=
        ⟨by linarith [u.2.1], by linarith [u.2.2]⟩
      refine (h a _ hu).trans ?_
      show _ = (P (φ u)).1 a
      rw [runPath, Path.trans_apply]
      have e : ((φ u : unitInterval) : ℝ) = θ ((1 + u) / 2) - 1 / 2 := rfl
      by_cases hle : θ ((1 + (u : ℝ)) / 2) ≤ 1
      · rw [if_pos hle, dif_pos (by rw [e]; linarith)]
        show _ = b.path a ((1 + 2 * (φ u : ℝ)) / 2)
        rw [e]
        ring_nf
      · rw [if_neg hle, dif_neg (by rw [e]; linarith)]
        show _ = b'.path (b.perm.onStrands a) ((1 + (2 * (φ u : ℝ) - 1)) / 2)
        rw [e]
        ring_nf))
  show Path.Homotopic.Quotient.mk hγ.toPath = Path.Homotopic.Quotient.mk P
  rw [hP]
  exact Path.Homotopic.Quotient.eq.2 ⟨(Path.Homotopy.reparam P φ hφ hφ0 hφ1).symm⟩

/-- Any two geometric braids can be run one after the other. -/
theorem exists_runPath (b b' : CableBraid k) :
    ∃ (c : CableBraid k) (θ : ℝ → ℝ), Continuous θ ∧ θ (1 / 2) = 1 / 2 ∧ θ 1 = 3 / 2 ∧
      (∀ ρ ∈ Icc (1 / 2 : ℝ) 1, θ ρ ∈ Icc (1 / 2 : ℝ) (3 / 2)) ∧
      ∀ a, ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, c.path a ρ = runPath b b' θ a ρ := by
  have h₁ := b.isBraidPath.isFlatBraid_flattenPath
  have h₂ := b'.isBraidPath.isFlatBraid_flattenPath
  have hf0 : ∀ r ≤ (1 / 2 : ℝ), flatTime r = 1 / 2 := fun r hr => shrinkFactor_of_le hr
  have hf1 : ∀ r, (1 : ℝ) ≤ r → flatTime r = 1 := fun r hr => shrinkFactor_of_ge hr
  refine ⟨⟨_, _, isBraidPath_braidStack h₁ h₂⟩,
    fun r => flatTime (2 * shrinkRadius r) + flatTime (shrinkRadius r) - 1 / 2,
    ((contDiff_flatTime.continuous.comp (continuous_const.mul contDiff_shrinkRadius.continuous)).add
      (contDiff_flatTime.continuous.comp contDiff_shrinkRadius.continuous)).sub continuous_const,
    ?_, ?_, fun r _ => ?_, fun a r _ => ?_⟩
  · dsimp only
    rw [shrinkRadius_half, hf0 _ (by norm_num), hf0 _ (by norm_num)]
    norm_num
  · dsimp only
    rw [shrinkRadius_one, hf1 _ (by norm_num), hf1 _ le_rfl]
    norm_num
  · have h := flatTime_mem (2 * shrinkRadius r)
    have h' := flatTime_mem (shrinkRadius r)
    constructor <;> linarith [h.1, h.2, h'.1, h'.2]
  · show stackedPath _ _ _ a (shrinkRadius r) = _
    rw [runPath]
    rcases le_or_gt (shrinkRadius r) (1 / 2) with h | h
    · rw [stackedPath_of_le h₂ a h, hf0 _ h, if_pos (by linarith [(flatTime_mem
        (2 * shrinkRadius r)).2]), flattenPath, add_sub_cancel_right]
    · rw [stackedPath_of_ge h₁ a h.le, hf1 (2 * shrinkRadius r) (by linarith), flattenPath]
      rcases eq_or_lt_of_le (flatTime_mem (shrinkRadius r)).1 with e | e
      · rw [← e, if_pos (by norm_num), (b'.isBraidPath.2.1 _).1]
        norm_num
        exact (b.isBraidPath.2.1 a).2.symm
      · rw [if_neg (by linarith)]
        ring_nf

/-- Two geometric braids have the same elements exactly when they are homotopic. -/
theorem classValue_eq_iff (b b' : CableBraid k) :
    (∀ l, classValue l (braidClass b) = classValue l (braidClass b')) ↔
      ∃ H : ℝ × ℝ → Strand k → ℂ, Continuous H ∧
        (∀ ρ ∈ Icc (1 / 2 : ℝ) 1, ∀ a, H (0, ρ) a = b.path a ρ ∧ H (1, ρ) a = b'.path a ρ) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, (∀ a, H (s, 1 / 2) a = a.point ∧ H (s, 1) a = b.path a 1) ∧
          ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, H (s, ρ) ∈ strandConfigurations k := by
  constructor
  · intro h
    have hp : b.perm = b'.perm := placePerm_injective fun l => inv_injective
      ((toPerm_classValue l _).symm.trans ((congrArg _ (h l)).trans (toPerm_classValue l _)))
    obtain ⟨σ, γ, hγ⟩ := b
    obtain ⟨σ', γ', hγ'⟩ := b'
    obtain rfl : σ = σ' := hp
    obtain ⟨F⟩ := Path.Homotopic.Quotient.eq.1 (class_eq h)
    let pr : ℝ → unitInterval := projIcc 0 1 zero_le_one
    have hr : ∀ r ∈ Icc (1 / 2 : ℝ) 1, ((pr (2 * r - 1) : unitInterval) : ℝ) = 2 * r - 1 :=
      fun r hr => by
        simp only [pr]
        rw [projIcc_of_mem _ ⟨by linarith [hr.1], by linarith [hr.2]⟩]
    refine ⟨fun x => (F (pr x.1, pr (2 * x.2 - 1))).1, ?_, fun ρ hρ a => ⟨?_, ?_⟩,
      fun s hs => ⟨fun a => ⟨?_, ?_⟩, fun ρ _ => (F _).2⟩⟩
    · exact continuous_subtype_val.comp (F.continuous.comp ((continuous_projIcc.comp
        continuous_fst).prodMk (continuous_projIcc.comp
          ((continuous_const.mul continuous_snd).sub continuous_const))))
    · dsimp only
      rw [show pr 0 = 0 from projIcc_left (h := zero_le_one), F.apply_zero]
      show γ a ((1 + (pr (2 * ρ - 1) : ℝ)) / 2) = γ a ρ
      rw [hr ρ hρ]
      ring_nf
    · dsimp only
      rw [show pr 1 = 1 from projIcc_right (h := zero_le_one), F.apply_one]
      show γ' a ((1 + (pr (2 * ρ - 1) : ℝ)) / 2) = γ' a ρ
      rw [hr ρ hρ]
      ring_nf
    · dsimp only
      rw [show pr (2 * (1 / 2) - 1) = 0 by simp [pr], F.source]
      exact congrArg Strand.point (CablePerm.onStrands_one a)
    · dsimp only
      rw [show pr (2 * 1 - 1) = 1 by norm_num [pr, projIcc], F.target]
      exact (hγ.2.1 a).2.symm
  · rintro ⟨H, hH, hends, hs⟩ l
    have hp : b.perm = b'.perm := onStrands_injective fun a => by
      rw [← (b.isBraidPath.2.1 a).2, ← (b'.isBraidPath.2.1 a).2,
        ← ((hs 1 ⟨zero_le_one, le_rfl⟩).1 a).2, (hends 1 ⟨by norm_num, le_rfl⟩ a).2]
    obtain ⟨σ, γ, hγ⟩ := b
    obtain ⟨σ', γ', hγ'⟩ := b'
    obtain rfl : σ = σ' := hp
    have ht : ∀ u : unitInterval, (1 + (u : ℝ)) / 2 ∈ Icc (1 / 2 : ℝ) 1 := fun u =>
      ⟨by linarith [u.2.1], by linarith [u.2.2]⟩
    refine congrArg (classValue l) (Path.Homotopic.Quotient.eq.2 ⟨{
      toFun := fun x => ⟨H (x.1, (1 + x.2) / 2), (hs x.1 x.1.2).2 _ (ht x.2)⟩
      continuous_toFun := Continuous.subtype_mk (hH.comp ((continuous_subtype_val.comp
        continuous_fst).prodMk ((continuous_const.add (continuous_subtype_val.comp
          continuous_snd)).div_const 2))) _
      map_zero_left := fun u => Subtype.ext (funext fun a => (hends _ (ht u) a).1)
      map_one_left := fun u => Subtype.ext (funext fun a => (hends _ (ht u) a).2)
      prop' := fun s u hu => Subtype.ext (funext fun a => ?_) }⟩)
    show H (s, (1 + (u : ℝ)) / 2) a = γ a ((1 + (u : ℝ)) / 2)
    rcases hu with rfl | hu
    · rw [Icc.coe_zero, add_zero, ((hs s s.2).1 a).1]
      exact (hγ.2.1 a).1.symm
    · rw [mem_singleton_iff] at hu
      subst hu
      rw [Icc.coe_one, show ((1 : ℝ) + 1) / 2 = 1 by norm_num]
      exact ((hs s s.2).1 a).2

end StatementNotions.BraidClasses

end
