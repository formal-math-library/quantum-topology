import Canon.Lemmas.Brouwer.Sphere
import Canon.Models.DiagramSpectra.Sequence
import Canon.Models.DiagramSpectra.Weq
import Mathlib.Topology.Category.TopCat.Basic

/-!
# The spectrification of the sphere prespectrum

The `n`-th space is the colimit of `Sⁿ → ΩSⁿ⁺¹ → Ω²Sⁿ⁺² → ⋯`, in the compactly generated
refinement.  A continuous map from a compact space lands in a stage, so the structure maps induce
bijections on maps from compact spaces and the result is an Ω-spectrum.  Its zeroth space is not
path connected, since the identity of a sphere is not null-homotopic.
-/

open CategoryTheory KTop KTopStar Topology OnePoint DiagramSpectra
open scoped unitInterval

attribute [local instance] DiagramSpectraModels.homTopology

noncomputable section

namespace DiagramSpectraModels

namespace Spectrification

/-- The circle `(ℝ¹)⁺` as a topological space. -/
abbrev S1 : Type := OnePoint (Fin 1 → ℝ)

/-- A space with a base point. -/
abbrev Pointed : Type 1 := Σ T : TopCat.{0}, T

/-- The based loops on a based space. -/
abbrev loops (P : Pointed) : Pointed :=
  ⟨TopCat.of (BasedLoops P.1 P.2), ⟨ContinuousMap.const _ P.2, rfl⟩⟩

/-- The `k`-th stage `ΩᵏSⁿ⁺ᵏ` of the `n`-th space. -/
def stage : ℕ → ℕ → Pointed
  | 0, n => ⟨TopCat.of (OnePoint (Fin n → ℝ)), ∞⟩
  | k + 1, n => loops (stage k (n + 1))

/-- The stages are Hausdorff. -/
theorem t2Space_stage : ∀ k n, T2Space (stage k n).1
  | 0, n => inferInstanceAs (T2Space (OnePoint (Fin n → ℝ)))
  | k + 1, n => by
    have := t2Space_stage k (n + 1)
    exact inferInstanceAs (T2Space (BasedLoops (stage k (n + 1)).1 (stage k (n + 1)).2))

/-- The bonding maps, with their value at the base point. -/
def bondData : ∀ k n,
    {f : C((stage k n).1, (stage (k + 1) n).1) // f (stage k n).2 = (stage (k + 1) n).2}
  | 0, n =>
    let F : C(OnePoint (Fin n → ℝ) × S1, OnePoint (Fin (n + 1) → ℝ)) :=
      ⟨appendPt, continuous_appendPt⟩
    ⟨⟨fun x => ⟨F.curry x, appendPt_infty_right x⟩, F.curry.continuous.subtype_mk _⟩,
      Subtype.ext (ContinuousMap.ext fun _ => rfl)⟩
  | k + 1, n =>
    ⟨loopsPostcomp (bondData k (n + 1)).1 (bondData k (n + 1)).2,
      Subtype.ext (ContinuousMap.ext fun _ => (bondData k (n + 1)).2)⟩

/-- The bonding map `ΩᵏSⁿ⁺ᵏ → Ωᵏ⁺¹Sⁿ⁺ᵏ⁺¹`. -/
abbrev bond (k n : ℕ) : C((stage k n).1, (stage (k + 1) n).1) :=
  (bondData k n).1

/-- Bonding maps are closed embeddings. -/
theorem isClosedEmbedding_bond : ∀ k n, IsClosedEmbedding (bond k n) := by
  intro k
  induction k with
  | zero =>
    intro n
    have : T2Space (stage (0 + 1) n).1 := t2Space_stage 1 n
    have : CompactSpace (stage 0 n).1 := inferInstanceAs (CompactSpace (OnePoint (Fin n → ℝ)))
    refine (bond 0 n).continuous.isClosedEmbedding fun x y h => ?_
    have h1 := congrArg
      (fun φ : BasedLoops (stage 0 (n + 1)).1 (stage 0 (n + 1)).2 => φ.1 ((0 : Fin 1 → ℝ) : S1)) h
    change appendPt (x, _) = appendPt (y, _) at h1
    induction x using OnePoint.rec with
    | infty =>
      induction y using OnePoint.rec with
      | infty => rfl
      | coe v => exact absurd h1 (infty_ne_coe _)
    | coe u =>
      induction y using OnePoint.rec with
      | infty => exact absurd h1 (coe_ne_infty _)
      | coe v =>
        refine congrArg OnePoint.some (funext fun i => ?_)
        have h2 := congrFun (coe_eq_coe.1 h1) (Fin.castAdd 1 i)
        rwa [Fin.append_left, Fin.append_left] at h2
  | succ k ih =>
    intro n
    let f := bond k (n + 1)
    have hi : IsInducing (fun φ : BasedLoops (stage k (n + 1)).1 (stage k (n + 1)).2 =>
        f.comp φ.1) :=
      (ContinuousMap.isInducing_postcomp f (ih (n + 1)).isInducing).comp IsInducing.subtypeVal
    refine ⟨⟨IsInducing.of_comp (bond (k + 1) n).continuous continuous_subtype_val hi, ?_⟩, ?_⟩
    · intro φ ψ h
      exact Subtype.ext (ContinuousMap.ext fun t => (ih (n + 1)).injective
        (congrArg (fun χ : BasedLoops (stage (k + 1) (n + 1)).1 _ => χ.1 t) h))
    · have hr : Set.range (bond (k + 1) n) =
          ⋂ t, {χ : BasedLoops (stage (k + 1) (n + 1)).1 (stage (k + 1) (n + 1)).2 |
            χ.1 t ∈ Set.range f} := by
        ext χ
        constructor
        · rintro ⟨φ, rfl⟩
          exact Set.mem_iInter.2 fun t => ⟨φ.1 t, rfl⟩
        · intro hχ
          choose ψ hψ using fun t => Set.mem_iInter.1 hχ t
          have hψc : Continuous ψ := (ih (n + 1)).isInducing.continuous_iff.2
            (χ.1.continuous.congr fun t => (hψ t).symm)
          refine ⟨⟨⟨ψ, hψc⟩, (ih (n + 1)).injective ?_⟩,
            Subtype.ext (ContinuousMap.ext hψ)⟩
          exact ((hψ ∞).trans χ.2).trans (bondData k (n + 1)).2.symm
      rw [hr]
      exact isClosed_iInter fun t => (ih (n + 1)).isClosed_range.preimage
        ((ContinuousEvalConst.continuous_eval_const t).comp continuous_subtype_val)

variable {n : ℕ}

/-- The map between stages. -/
def up (n : ℕ) {k j : ℕ} (h : k ≤ j) : (stage k n).1 → (stage j n).1 :=
  Nat.leRecOn (C := fun k => (stage k n).1) h (fun {k} => bond k n)

/-- The map from a stage to itself. -/
theorem up_self {k : ℕ} (x : (stage k n).1) : up n le_rfl x = x :=
  Nat.leRecOn_self (C := fun k => (stage k n).1) x

/-- One more bonding map. -/
theorem up_succ {k j : ℕ} (h : k ≤ j) (x : (stage k n).1) :
    up n (h.trans j.le_succ) x = bond j n (up n h x) :=
  Nat.leRecOn_succ (C := fun k => (stage k n).1) h x

/-- Composites of maps between stages. -/
theorem up_trans {k j l : ℕ} (h : k ≤ j) (h' : j ≤ l) (x : (stage k n).1) :
    up n (h.trans h') x = up n h' (up n h x) :=
  Nat.leRecOn_trans (C := fun k => (stage k n).1) h h' x

/-- The maps between stages are closed embeddings. -/
theorem isClosedEmbedding_up {k j : ℕ} (h : k ≤ j) : IsClosedEmbedding (up n h) := by
  induction h with
  | refl =>
    rw [show up n (le_refl k) = id from funext fun x => up_self x]
    exact IsClosedEmbedding.id
  | @step j h ih =>
    rw [show up n (Nat.le.step h) = bond j n ∘ up n h from funext fun x => up_succ h x]
    exact (isClosedEmbedding_bond j n).comp ih

/-- The point of a sphere in a later stage. -/
def unitStage : ∀ k n, OnePoint (Fin n → ℝ) → (stage k n).1
  | 0, _, x => x
  | k + 1, n, x => bond k n (unitStage k n x)

/-- Identification of a point with its image in the next stage. -/
def Rel (n : ℕ) (p q : Σ k, (stage k n).1) : Prop :=
  q = ⟨p.1 + 1, bond p.1 n p.2⟩

/-- The colimit of the stages. -/
abbrev Colim (n : ℕ) : Type :=
  Quot (Rel n)

/-- The inclusion of a stage. -/
def incl (k n : ℕ) : C((stage k n).1, Colim n) :=
  ⟨fun x => Quot.mk _ ⟨k, x⟩, continuous_quot_mk.comp continuous_sigmaMk⟩

/-- A point and its image in a later stage agree. -/
theorem incl_up {k j : ℕ} (h : k ≤ j) (x : (stage k n).1) : incl j n (up n h x) = incl k n x := by
  induction h with
  | refl => rw [up_self]
  | @step j h ih =>
    rw [up_succ h x]
    exact (Quot.sound (r := Rel n) (a := ⟨j, up n h x⟩) rfl).symm.trans ih

/-- Every point lies in a stage. -/
theorem exists_incl (p : Colim n) : ∃ k x, incl k n x = p := by
  induction p using Quot.ind with
  | mk a => exact ⟨a.1, a.2, rfl⟩

/-- The point of a sphere and its image in a later stage agree. -/
theorem incl_unitStage : ∀ (k : ℕ) (x : OnePoint (Fin n → ℝ)),
    incl k n (unitStage k n x) = incl 0 n x
  | 0, _ => rfl
  | k + 1, x => (Quot.sound (r := Rel n) (a := ⟨k, unitStage k n x⟩) rfl).symm.trans
      (incl_unitStage k x)

/-- The base points of the stages agree. -/
theorem incl_base : ∀ k : ℕ, incl k n (stage k n).2 = incl 0 n ∞
  | 0 => rfl
  | k + 1 => ((congrArg (incl (k + 1) n) (bondData k n).2).symm.trans
      (Quot.sound (r := Rel n) (a := ⟨k, (stage k n).2⟩) rfl).symm).trans (incl_base k)

/-- Equal points of two stages agree in every later stage. -/
theorem up_eq_of_incl_eq {k l : ℕ} {x : (stage k n).1} {y : (stage l n).1}
    (h : incl k n x = incl l n y) {j : ℕ} (hk : k ≤ j) (hl : l ≤ j) :
    up n hk x = up n hl y := by
  have key : ∀ p q : Σ k, (stage k n).1, Relation.EqvGen (Rel n) p q →
      ∀ (j : ℕ) (hp : p.1 ≤ j) (hq : q.1 ≤ j), up n hp p.2 = up n hq q.2 := by
    intro p q hpq
    induction hpq with
    | rel p q hr =>
      intro j hp hq
      subst hr
      refine (up_trans p.1.le_succ hq p.2).trans (congrArg (up n hq) ?_)
      exact (up_succ le_rfl p.2).trans (congrArg (bond p.1 n) (up_self p.2))
    | refl p => intro j hp hq; rfl
    | symm p q _ ih => intro j hp hq; exact (ih j hq hp).symm
    | trans p q r _ _ ih ih' =>
      intro j hp hr
      refine (isClosedEmbedding_up (n := n) (Nat.le_max_left j q.1)).injective ?_
      rw [← up_trans, ← up_trans]
      exact (ih _ _ (Nat.le_max_right j q.1)).trans (ih' _ _ _)
  exact key ⟨k, x⟩ ⟨l, y⟩ (Quot.eqvGen_exact h) j hk hl

/-- The inclusions are injective. -/
theorem incl_injective (k n : ℕ) : Function.Injective (incl k n) := fun x y h => by
  simpa only [up_self] using up_eq_of_incl_eq h le_rfl le_rfl

/-- The inclusions are closed embeddings. -/
theorem isClosedEmbedding_incl (k n : ℕ) : IsClosedEmbedding (incl k n) := by
  refine .of_continuous_injective_isClosedMap (incl k n).continuous (incl_injective k n)
    fun C hC => ?_
  rw [← isQuotientMap_quot_mk.isClosed_preimage, isClosed_sigma_iff]
  intro l
  have h : Sigma.mk l ⁻¹' (Quot.mk (Rel n) ⁻¹' (incl k n '' C)) =
      up n (Nat.le_max_right k l) ⁻¹' (up n (Nat.le_max_left k l) '' C) := by
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      exact ⟨x, hx, up_eq_of_incl_eq (y := y) hxy (Nat.le_max_left k l) (Nat.le_max_right k l)⟩
    · rintro ⟨x, hx, hxy⟩
      refine ⟨x, hx, ?_⟩
      change incl k n x = incl l n y
      rw [← incl_up (Nat.le_max_left k l), hxy, incl_up]
  rw [h]
  exact ((isClosedEmbedding_up _).isClosedMap C hC).preimage (isClosedEmbedding_up _).continuous

/-- Points of the colimit are closed. -/
theorem t1Space_colim (n : ℕ) : T1Space (Colim n) := ⟨fun p => by
  obtain ⟨k, x, rfl⟩ := exists_incl p
  have := t2Space_stage k n
  have h := (isClosedEmbedding_incl k n).isClosedMap {x} isClosed_singleton
  rwa [Set.image_singleton] at h⟩

/-- The stages increase. -/
theorem range_incl_mono {k l : ℕ} (h : k ≤ l) :
    Set.range (incl k n) ⊆ Set.range (incl l n) := by
  rintro p ⟨x, rfl⟩
  exact ⟨up n h x, incl_up h x⟩

/-- A compact set lies in a stage. -/
theorem exists_range_subset {K : Type} [TopologicalSpace K] [CompactSpace K] (g : C(K, Colim n)) :
    ∃ k, Set.range g ⊆ Set.range (incl k n) := by
  by_contra hcon
  simp only [not_exists, Set.not_subset] at hcon
  choose x hxg hx using hcon
  have hcl : ∀ A : Set (Colim n), A ⊆ Set.range x → IsClosed A := fun A hA => by
    rw [← isQuotientMap_quot_mk.isClosed_preimage, isClosed_sigma_iff]
    intro l
    have := t2Space_stage l n
    refine Set.Finite.isClosed (Set.Finite.of_finite_image (f := incl l n) ?_
      (incl_injective l n).injOn)
    refine ((Finset.range l).finite_toSet.image x).subset ?_
    rintro p ⟨y, hy, rfl⟩
    obtain ⟨i, hi⟩ := hA hy
    change x i = incl l n y at hi
    refine ⟨i, Finset.mem_coe.2 (Finset.mem_range.2 ?_), hi⟩
    by_contra hil
    exact hx i (range_incl_mono (Nat.le_of_not_lt hil) ⟨y, hi.symm⟩)
  have hdisc : IsDiscrete (Set.range x) := by
    refine ⟨discreteTopology_iff_forall_isClosed.2 fun A => ?_⟩
    refine isClosed_induced_iff.2 ⟨Subtype.val '' A, hcl _ ?_, ?_⟩
    · rintro p ⟨q, -, rfl⟩
      exact q.2
    · exact Set.preimage_image_eq _ Subtype.val_injective
  have hfin : (Set.range x).Finite := ((isCompact_range g.continuous).of_isClosed_subset
    (hcl _ subset_rfl) (Set.range_subset_iff.2 hxg)).finite hdisc
  choose k y hy using fun p : Set.range x => exists_incl p.1
  have : Finite (Set.range x) := hfin.to_subtype
  obtain ⟨N, hN⟩ := Finite.exists_le k
  exact hx N (range_incl_mono (hN ⟨x N, ⟨N, rfl⟩⟩) ⟨_, hy ⟨x N, ⟨N, rfl⟩⟩⟩)

/-- A map from a compact space factors through every sufficiently late stage. -/
theorem exists_lift {K : Type} [TopologicalSpace K] [CompactSpace K] (g : C(K, Colim n)) :
    ∃ k, ∀ j, k ≤ j → ∃ g' : C(K, (stage j n).1), ∀ t, incl j n (g' t) = g t := by
  obtain ⟨k, hk⟩ := exists_range_subset g
  refine ⟨k, fun j hj => ?_⟩
  choose g' hg' using fun t => range_incl_mono hj (hk ⟨t, rfl⟩)
  exact ⟨⟨g', (isClosedEmbedding_incl j n).isInducing.continuous_iff.2
    (g.continuous.congr fun t => (hg' t).symm)⟩, hg'⟩

/-- The compactly generated refinement of the colimit is weak Hausdorff. -/
theorem isWH_kify_colim (n : ℕ) (p : Colim n) : IsWH (ofPt (kify (Colim n)) (toK p)) := by
  refine ⟨fun K g => ?_⟩
  have hc₀ : Continuous fun t => fromK (T := Colim n) (g t) :=
    (WithGeneratedByTopology.continuous_equiv (X := KTest.{0}) (Y := Colim n)).comp g.continuous
  let g₀ : C(K, Colim n) := ⟨_, hc₀⟩
  obtain ⟨k, hk⟩ := exists_lift g₀
  obtain ⟨g', hg'⟩ := hk k le_rfl
  have := t2Space_stage k n
  have hc : IsClosed (Set.range g₀) := by
    rw [show Set.range g₀ = incl k n '' Set.range g' from
      (congrArg Set.range (funext fun t => (hg' t).symm)).trans (Set.range_comp _ _)]
    exact (isClosedEmbedding_incl k n).isClosedMap _ (isCompact_range g'.continuous).isClosed
  have hr : Set.range g = fromK (T := Colim n) ⁻¹' Set.range g₀ := by
    ext z
    exact ⟨fun ⟨t, ht⟩ => ⟨t, congrArg (fromK (T := Colim n)) ht⟩,
      fun ⟨t, ht⟩ => ⟨t, (WithGeneratedByTopology.equiv (X := KTest.{0}) (Y := Colim n)).injective ht⟩⟩
  rw [hr]
  exact hc.preimage WithGeneratedByTopology.continuous_equiv

/-- The structure map on a stage. -/
def shiftStage (n : ℕ) : ∀ k, C((stage k n).1 × S1, Colim (n + 1))
  | 0 => (incl 0 (n + 1)).comp ⟨appendPt, continuous_appendPt⟩
  | k + 1 => (incl k (n + 1)).comp ⟨fun p => p.1.1 p.2,
      (continuous_subtype_val.comp continuous_fst).eval continuous_snd⟩

/-- The structure map commutes with the bonding maps. -/
theorem shiftStage_bond (k : ℕ) (x : (stage k n).1) (v : S1) :
    shiftStage n (k + 1) (bond k n x, v) = shiftStage n k (x, v) := by
  cases k with
  | zero => rfl
  | succ k => exact (Quot.sound (r := Rel (n + 1)) (a := ⟨k, x.1 v⟩) rfl).symm

/-- The structure map `colim × S¹ → colim`. -/
def shift (n : ℕ) : C(Colim n × S1, Colim (n + 1)) :=
  ⟨fun p => Quot.lift (fun a : Σ k, (stage k n).1 => shiftStage n a.1 (a.2, p.2))
      (fun a b h => by subst h; exact (shiftStage_bond a.1 a.2 p.2).symm) p.1,
    isQuotientMap_quot_mk.continuous_lift_prod_left <| by
      have h : Continuous ((fun q : Σ k, (stage k n).1 × S1 => shiftStage n q.1 q.2) ∘
          Homeomorph.sigmaProdDistrib) :=
        (continuous_sigma fun k => (shiftStage n k).continuous).comp
          Homeomorph.sigmaProdDistrib.continuous
      exact h⟩

/-- The spectrification of the sphere prespectrum, as a sequence. -/
def seq : Seq where
  X n := ⟨ofPt (kify (Colim n)) (toK (incl 0 n ∞)), isWH_kify_colim n _⟩
  s n := ⟨fun p => toK (shift n (kifyCounit (Colim n) p.1, p.2)), by
    have : UCompactlyGeneratedSpace.{0} (kify (Colim n)) :=
      (KTop.isGeneratedBy_iff _).1 (kify (Colim n)).property
    have : CompactlyGeneratedSpace (kify (Colim n) × S1) :=
      compactlyGeneratedSpace_prod_of_compactSpace
    have : IsGeneratedBy KTest.{0} (kify (Colim n) × S1) :=
      (KTop.isGeneratedBy_iff _).2 inferInstance
    exact continuous_toK_comp (A := GeneratedByTopCat.of (kify (Colim n) × S1))
      (fun p => shift n (kifyCounit (Colim n) p.1, p.2))
      ((shift n).continuous.comp
        (((kifyCounit (Colim n)).continuous.comp continuous_fst).prodMk continuous_snd))⟩
  s_base n v := rfl
  s_infty n x := by
    obtain ⟨k, y, hy⟩ := exists_incl (kifyCounit (Colim n) x)
    change toK (shift n (kifyCounit (Colim n) x, ∞)) = toK (incl 0 (n + 1) ∞)
    rw [← hy]
    refine congrArg toK ?_
    change shiftStage n k (y, ∞) = _
    cases k with
    | zero => exact congrArg (incl 0 (n + 1)) (appendPt_infty_right y)
    | succ k =>
      exact (congrArg (incl k (n + 1)) y.2).trans (incl_base k)

/-- The spectrification of the sphere spectrum. -/
abbrev E : Spectra sphereMonoid :=
  seq.spectrum

/-- It is an Ω-spectrum. -/
theorem isOmegaSpectrum : IsOmegaSpectrum (𝟭 _) theta E := by
  intro n
  refine isWeakHomotopyEquiv_of_lift _ (fun x y h => ?_) ?_
  · have hv : ∀ v : S1, shift n (kifyCounit (Colim n) x, v) = shift n (kifyCounit (Colim n) y, v) :=
      fun v => congrArg (fromK (T := Colim (n + 1)))
        (((seq.adjointStructureMap_apply n x v).symm.trans
          (congrArg (fun φ : Loops (𝟭 _) E (n + 1) => φ.1 v) h)).trans
          (seq.adjointStructureMap_apply n y v))
    refine (WithGeneratedByTopology.equiv (X := KTest.{0}) (Y := Colim n)).injective ?_
    change kifyCounit (Colim n) x = kifyCounit (Colim n) y
    obtain ⟨a, x', hx⟩ := exists_incl (kifyCounit (Colim n) x)
    obtain ⟨b, y', hy⟩ := exists_incl (kifyCounit (Colim n) y)
    rw [← hx, ← hy] at hv ⊢
    have ha : a ≤ max a b + 1 := (Nat.le_max_left a b).trans (Nat.le_succ _)
    have hb : b ≤ max a b + 1 := (Nat.le_max_right a b).trans (Nat.le_succ _)
    rw [← incl_up ha, ← incl_up hb] at hv ⊢
    refine congrArg (incl _ n) (Subtype.ext (ContinuousMap.ext fun v => ?_))
    exact incl_injective (max a b) (n + 1) (hv v)
  · intro K _ _ _ g
    let G : C(K × S1, Colim (n + 1)) := ⟨fun p => fromK (T := Colim (n + 1)) ((g p.1).1 p.2),
      WithGeneratedByTopology.continuous_equiv.comp
        ((continuous_subtype_val.comp (g.continuous.comp continuous_fst)).eval continuous_snd)⟩
    obtain ⟨k, hk⟩ := exists_lift G
    obtain ⟨G', hG'⟩ := hk k le_rfl
    have hinf : ∀ t, G' (t, ∞) = (stage k (n + 1)).2 := fun t => incl_injective k (n + 1) (by
      rw [hG']
      refine (congrArg (fromK (T := Colim (n + 1))) (g t).2).trans ?_
      exact (incl_base k).symm)
    let g₁ : C(K, (stage (k + 1) n).1) :=
      ⟨fun t => ⟨G'.curry t, hinf t⟩, G'.curry.continuous.subtype_mk _⟩
    refine ⟨⟨fun t => toK (T := Colim n) (incl (k + 1) n (g₁ t)),
      continuous_toK_of_compact ((incl (k + 1) n).continuous.comp g₁.continuous)⟩,
      ContinuousMap.ext fun t => Subtype.ext (ContinuousMap.ext fun v => ?_)⟩
    refine (seq.adjointStructureMap_apply n _ v).trans ?_
    exact congrArg toK (hG' (t, v))

/-- Iterated evaluation of a loop, in a sphere of dimension `n + k = m`. -/
def ev : ∀ k n m, n + k = m → (stage k n).1 → (Fin k → S1) → OnePoint (Fin m → ℝ)
  | 0, _, _, h, x, _ => OnePoint.map (fun v => v ∘ Fin.cast h.symm) x
  | k + 1, n, m, h, φ, w => ev k (n + 1) m (by omega) (φ.1 (w 0)) (Fin.tail w)

/-- Iterated evaluation is continuous. -/
theorem continuous_ev : ∀ k n m (h : n + k = m),
    Continuous fun p : (stage k n).1 × (Fin k → S1) => ev k n m h p.1 p.2 := by
  intro k
  induction k with
  | zero =>
    intro n m h
    obtain rfl : n = m := h
    refine continuous_fst.congr fun p => ?_
    exact (congrFun OnePoint.map_id p.1).symm
  | succ k ih =>
    intro n m h
    exact (ih (n + 1) m (by omega)).comp
      (((continuous_subtype_val.comp continuous_fst).eval
        ((continuous_apply 0).comp continuous_snd)).prodMk
        (continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd))

/-- Evaluation of the constant loop. -/
theorem ev_base : ∀ k n m (h : n + k = m) (w : Fin k → S1), ev k n m h (stage k n).2 w = ∞ := by
  intro k
  induction k with
  | zero => intro n m h w; rfl
  | succ k ih => intro n m h w; exact ih _ _ _ _

/-- Evaluation at a point with an infinite coordinate. -/
theorem ev_infty : ∀ k n m (h : n + k = m) (φ : (stage k n).1) (w : Fin k → S1),
    (∃ i, w i = ∞) → ev k n m h φ w = ∞ := by
  intro k
  induction k with
  | zero => rintro n m h φ w ⟨i, -⟩; exact i.elim0
  | succ k ih =>
    rintro n m h φ w ⟨i, hi⟩
    induction i using Fin.cases with
    | zero =>
      refine (congrArg (fun x => ev k (n + 1) m _ x (Fin.tail w)) ?_).trans (ev_base _ _ _ _ _)
      rw [hi]
      exact φ.2
    | succ i => exact ih _ _ _ _ _ ⟨i, hi⟩

/-- The image of a point of the sphere in a later stage, applied to a coordinate. -/
theorem unitStage_succ_apply : ∀ (k : ℕ) (n : ℕ) (x : OnePoint (Fin n → ℝ)) (v : S1),
    (unitStage (k + 1) n x).1 v = unitStage k (n + 1) (appendPt (x, v))
  | 0, _, _, _ => rfl
  | k + 1, n, x, v => congrArg (bond k (n + 1)) (unitStage_succ_apply k n x v)

/-- The coordinates of a point followed by those of `k` more. -/
def joinCoords {n k m : ℕ} (h : n + k = m) (u : Fin n → ℝ) (a : Fin k → Fin 1 → ℝ) :
    Fin m → ℝ :=
  fun i => if hi : (i : ℕ) < n then u ⟨i, hi⟩ else a ⟨i - n, by omega⟩ 0

/-- Evaluation of the image of a point of the sphere juxtaposes the coordinates. -/
theorem ev_unitStage_coe : ∀ k n m (h : n + k = m) (u : Fin n → ℝ) (a : Fin k → Fin 1 → ℝ),
    ev k n m h (unitStage k n (u : OnePoint (Fin n → ℝ))) (fun i => ((a i : Fin 1 → ℝ) : S1)) =
      ((joinCoords h u a : Fin m → ℝ) : OnePoint (Fin m → ℝ)) := by
  intro k
  induction k with
  | zero =>
    intro n m h u a
    obtain rfl : n = m := h
    exact congrArg OnePoint.some (funext fun i => (dif_pos i.2 : joinCoords rfl u a i = u i).symm)
  | succ k ih =>
    intro n m h u a
    refine (congrArg (fun z => ev k (n + 1) m _ z (Fin.tail fun i => ((a i : Fin 1 → ℝ) : S1)))
      (unitStage_succ_apply k n u (a 0 : Fin 1 → ℝ))).trans ?_
    refine (ih (n + 1) m (by omega) (Fin.append u (a 0)) (Fin.tail a)).trans ?_
    refine congrArg OnePoint.some (funext fun i => ?_)
    unfold joinCoords
    rcases Nat.lt_trichotomy (i : ℕ) n with hi | hi | hi
    · rw [dif_pos (hi.trans n.lt_succ_self), dif_pos hi]
      exact Fin.append_left u (a 0) ⟨i, hi⟩
    · rw [dif_pos (by omega), dif_neg (by omega)]
      refine (congrArg (Fin.append u (a 0))
        (show (⟨i, by omega⟩ : Fin (n + 1)) = Fin.natAdd n 0 from Fin.ext hi)).trans ?_
      rw [Fin.append_right]
      exact congrArg (fun j => a j 0) (Fin.ext (show 0 = (i : ℕ) - n by omega))
    · rw [dif_neg (by omega), dif_neg (by omega)]
      exact congrArg (fun j => a j 0) (Fin.ext (show (i : ℕ) - (n + 1) + 1 = (i : ℕ) - n by omega))

/-- The non-base point of the zero sphere in the zeroth space. -/
def unitPoint : (seq.X 0).obj.right :=
  toK (incl 0 0 ((Fin.elim0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)))

/-- The identity of `(ℝᵏ)⁺` is not homotopic to a constant map. -/
theorem not_nullhomotopic_sphere (k : ℕ) (H : C(I × OnePoint (Fin k → ℝ), OnePoint (Fin k → ℝ)))
    (c : OnePoint (Fin k → ℝ)) (h0 : ∀ p, H (0, p) = c) (h1 : ∀ p, H (1, p) = p) : False := by
  let e : OnePoint (Fin k → ℝ) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
    onePointEquivSphereOfFinrankEq (by simp)
  refine Brouwer.not_nullhomotopic_id_sphere (E := EuclideanSpace ℝ (Fin (k + 1)))
    ⟨e c, ⟨ContinuousMap.Homotopy.symm ?_⟩⟩
  exact
    { toFun := fun p => e (H (p.1, e.symm p.2))
      continuous_toFun := e.continuous.comp (H.continuous.comp
        (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
      map_zero_left := fun p => congrArg e (h0 _)
      map_one_left := fun p => (congrArg e (h1 _)).trans (e.apply_symm_apply p) }

/-- The zeroth space is not path connected. -/
theorem not_joined : ¬ Joined (base (seq.X 0).obj) unitPoint := by
  rintro ⟨γ⟩
  let γ₀ : C(I, Colim 0) := (kifyCounit (Colim 0)).comp ⟨γ, γ.continuous⟩
  obtain ⟨k₀, hk₀⟩ := exists_lift γ₀
  obtain ⟨k, hkk⟩ : ∃ k, k = k₀ + 1 := ⟨_, rfl⟩
  obtain ⟨γ', hγ'⟩ := hk₀ k (hkk ▸ k₀.le_succ)
  have e0 : γ' 0 = (stage k 0).2 := incl_injective k 0 (by
    refine ((hγ' 0).trans (congrArg (fromK (T := Colim 0)) γ.source)).trans ?_
    exact (incl_base k).symm)
  let one : (stage k 0).1 := unitStage k 0 ((Fin.elim0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))
  have e1 : γ' 1 = one :=
    incl_injective k 0 (((hγ' 1).trans (congrArg (fromK (T := Colim 0)) γ.target)).trans
      (incl_unitStage k _).symm)
  let Q : C(I × (Fin k → S1), I × OnePoint (Fin k → ℝ)) :=
    ⟨fun p => (p.1, ev k 0 k (Nat.zero_add k) one p.2), continuous_fst.prodMk
      ((continuous_ev k 0 k _).comp (continuous_const.prodMk continuous_snd))⟩
  have hcoe : ∀ a : Fin k → Fin 1 → ℝ, ev k 0 k (Nat.zero_add k) one (fun i => (a i : S1)) =
      ((fun i => a i 0 : Fin k → ℝ) : OnePoint (Fin k → ℝ)) := fun a => by
    refine (ev_unitStage_coe k 0 k _ Fin.elim0 a).trans (congrArg OnePoint.some (funext fun i => ?_))
    exact (dif_neg (Nat.not_lt_zero _)).trans rfl
  have hcases : ∀ w : Fin k → S1,
      (∃ i, w i = ∞) ∨ ∃ a : Fin k → Fin 1 → ℝ, w = fun i => (a i : S1) := fun w => by
    by_cases hw : ∃ i, w i = ∞
    · exact Or.inl hw
    · simp only [not_exists] at hw
      choose a ha using fun i => ne_infty_iff_exists.1 (hw i)
      exact Or.inr ⟨a, funext fun i => (ha i).symm⟩
  have hsurj : Function.Surjective Q := by
    rintro ⟨t, p⟩
    induction p using OnePoint.rec with
    | infty =>
      subst hkk
      exact ⟨(t, fun _ => ∞), Prod.ext rfl (ev_infty _ _ _ _ _ _ ⟨0, rfl⟩)⟩
    | coe v => exact ⟨(t, fun i => ((fun _ => v i : Fin 1 → ℝ) : S1)), Prod.ext rfl (hcoe _)⟩
  let H₀ : C(I × (Fin k → S1), OnePoint (Fin k → ℝ)) :=
    ⟨fun p => ev k 0 k (Nat.zero_add k) (γ' p.1) p.2, (continuous_ev k 0 k _).comp
      ((γ'.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  have hfib : Function.FactorsThrough H₀ Q := by
    rintro ⟨t, w⟩ ⟨t', w'⟩ h
    obtain rfl : t = t' := congrArg Prod.fst h
    have h' : ev k 0 k (Nat.zero_add k) one w = ev k 0 k (Nat.zero_add k) one w' :=
      congrArg Prod.snd h
    rcases hcases w with hw | ⟨a, rfl⟩ <;> rcases hcases w' with hw' | ⟨a', rfl⟩
    · exact (ev_infty _ _ _ _ _ _ hw).trans (ev_infty _ _ _ _ _ _ hw').symm
    · rw [ev_infty _ _ _ _ _ _ hw, hcoe] at h'
      exact absurd h' (infty_ne_coe _)
    · rw [ev_infty _ _ _ _ _ _ hw', hcoe] at h'
      exact absurd h' (coe_ne_infty _)
    · rw [hcoe, hcoe] at h'
      refine congrArg (fun a : Fin k → Fin 1 → ℝ => H₀ (t, fun i => (a i : S1))) ?_
      funext i j
      rw [Subsingleton.elim j 0]
      exact congrFun (coe_eq_coe.1 h') i
  have hQ : IsQuotientMap Q :=
    Q.continuous.isClosedMap.isQuotientMap Q.continuous hsurj
  let H := hQ.lift H₀ hfib
  have hH : ∀ p, H (Q p) = H₀ p := fun p => ContinuousMap.congr_fun (hQ.lift_comp H₀ hfib) p
  refine not_nullhomotopic_sphere k H ∞ (fun p => ?_) (fun p => ?_)
  · obtain ⟨⟨t, w⟩, hq⟩ := hsurj (0, p)
    obtain rfl : t = 0 := congrArg Prod.fst hq
    rw [← hq, hH]
    change ev k 0 k _ (γ' 0) w = ∞
    rw [e0, ev_base]
  · obtain ⟨⟨t, w⟩, hq⟩ := hsurj (1, p)
    obtain rfl : t = 1 := congrArg Prod.fst hq
    rw [← hq, hH]
    change ev k 0 k _ (γ' 1) w = _
    rw [e1]
    exact congrArg Prod.snd hq

end Spectrification

end DiagramSpectraModels
