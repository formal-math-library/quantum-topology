/-
Nets of all operators on finite sets of sites.
-/
import Canon.Lemmas.VonNeumann.EllTwoStandardForm
import Canon.Lemmas.VonNeumann.MatrixUnitsIndex
import Canon.Models.FurtherNotions.ConformalNets.SiteOperators
import Canon.Subfactor.GeneratedAlgebra

/-!
# Nets of operators on finite sets of sites

Let every interval have a set of sites, which embeddings carry along. The interval gets all
operators on `ℓ²` of the finite sets of its sites; a reflection transposes. When three subintervals
have no site in common and miss `n` sites of an interval, the algebra of the second and its mirror
image has index `16 ^ n` in what commutes with the two others: a configuration of the `2 n` missed
sites of the circle is one of `4 ^ n`.

## Main definitions

* `FurtherNotions.SiteNet.Sites`: sites of intervals.
* `FurtherNotions.SiteNet.Sites.net`: the net.

## Main results

* `FurtherNotions.SiteNet.Sites.minimalIndex_actions`: the index.
-/

open GroupVonNeumann VonNeumannAlgebra VonNeumannAlgebra.EllTwo ConformalNet ConformalNet.PairNet
open Filter Topology
open scoped InnerProductSpace ENNReal

noncomputable section

namespace FurtherNotions.SiteNet

open scoped Classical

open SmallNets (reverses)

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-! ### Matrix units of a finite factor -/

section Units

variable {P Q Y : Type} (e : P × Q ≃ Y)

/-- The matrix units of the operators on one factor. -/
def unit (i j : P) : GroupL2 Y →L[ℂ] GroupL2 Y :=
  amp e (InnerProductSpace.rankOne ℂ (delta i) (delta j))

theorem entry_rankOne (i j a b : P) :
    entry (InnerProductSpace.rankOne ℂ (delta i) (delta j)) a b =
      if a = i ∧ b = j then 1 else 0 := by
  simp only [entry, InnerProductSpace.rankOne_apply, inner_smul_right,
    orthonormal_iff_ite.1 orthonormal_delta]
  split_ifs <;> simp_all

variable [Fintype P] [DecidableEq P]

/-- An operator on a finite factor is a combination of the matrix units. -/
theorem amp_eq_sum (x : GroupL2 P →L[ℂ] GroupL2 P) :
    amp e x = ∑ i, ∑ j, entry x i j • unit e i j := by
  have hx : x = ∑ i, ∑ j, entry x i j • InnerProductSpace.rankOne ℂ (delta i) (delta j) := by
    refine ext_entry fun a b => ?_
    have h : entry (∑ i, ∑ j, entry x i j • InnerProductSpace.rankOne ℂ (delta i) (delta j)) a b =
        ∑ i, ∑ j, entry (entry x i j • InnerProductSpace.rankOne ℂ (delta i) (delta j)) a b := by
      simp only [entry, sum_apply, inner_sum]
    rw [h]
    simp only [entry_smul, entry_rankOne, ite_and, mul_ite, mul_one, mul_zero]
    simp
  conv_lhs => rw [hx]
  simp only [map_sum, map_smul]
  rfl

theorem isMatrixUnitsOf_unit : IsMatrixUnitsOf (unit e) 1 where
  mul i j k l := by
    rw [unit, unit, ← map_mul]
    refine (congrArg (amp e) (InnerProductSpace.rankOne_comp_rankOne _ _ _ _)).trans ?_
    rw [orthonormal_iff_ite.1 orthonormal_delta]
    split_ifs with h
    · rw [one_smul]
      rfl
    · rw [zero_smul, map_zero]
  star_eq i j := by
    rw [unit, ← map_star]
    exact congrArg (amp e) (InnerProductSpace.adjoint_rankOne _ _)
  sum_eq := by
    rw [← map_one (amp e), amp_eq_sum e 1]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [entry_one]

end Units

/-- Sites of intervals: a set for each interval and, for each embedding, an injection of the sets,
compatibly with composition. -/
structure Sites where
  /-- The sites of an interval. -/
  carrier : Interval → Type
  /-- The map of sites of an embedding. -/
  map : ∀ {I J : Interval}, Interval.Emb I J → carrier I → carrier J
  /-- It is injective. -/
  map_injective : ∀ {I J : Interval} (f : Interval.Emb I J), Function.Injective (map f)
  /-- The identity moves no site. -/
  map_id : ∀ (I : Interval) p, map (Interval.Emb.id I) p = p
  /-- Composites go to composites. -/
  map_comp : ∀ {I J K : Interval} (g : Interval.Emb J K) (f : Interval.Emb I J) p,
    map (g.comp f) p = map g (map f p)

namespace Sites

variable (F : Sites) {I J K : Interval}

/-- The space of an interval. -/
abbrev Space (K : Interval) : Type := GroupL2 (Finset (F.carrier K))

/-- The operator of an embedding. -/
def op (f : Interval.Emb I J) (x : F.Space I →L[ℂ] F.Space I) : F.Space J →L[ℂ] F.Space J :=
  amp (split (F.map f) (F.map_injective f)) (orient (reverses f) x)

theorem entry_op (f : Interval.Emb I J) (x : F.Space I →L[ℂ] F.Space I)
    (s t : Finset (F.carrier J)) :
    entry (F.op f x) s t = if Agree (F.map f) s t then
      entry (orient (reverses f) x) (pull (F.map f) (F.map_injective f) s)
        (pull (F.map f) (F.map_injective f) t) else 0 :=
  entry_amp_split _ _ _ s t

theorem op_id (x : F.Space I →L[ℂ] F.Space I) : F.op (Interval.Emb.id I) x = x :=
  ext_entry fun s t => by
    have hA : Agree (F.map (Interval.Emb.id I)) s t := fun p hp => absurd ⟨p, F.map_id I p⟩ hp
    have hp : ∀ u, pull (F.map (Interval.Emb.id I)) (F.map_injective _) u = u :=
      fun u => by ext p; simp [pull, F.map_id]
    rw [entry_op, if_pos hA, hp, hp, SmallNets.reverses_id]
    exact entry_orient false x s t

theorem op_comp (g : Interval.Emb J K) (f : Interval.Emb I J) (x : F.Space I →L[ℂ] F.Space I) :
    F.op (g.comp f) x = F.op g (F.op f x) := ext_entry fun s t => by
  have hs : F.map (g.comp f) = F.map g ∘ F.map f := funext fun p => F.map_comp g f p
  have hp : ∀ u, pull (F.map (g.comp f)) (F.map_injective _) u =
      pull (F.map f) (F.map_injective f) (pull (F.map g) (F.map_injective g) u) := fun u => by
    ext p; simp [pull, F.map_comp]
  rw [entry_op, entry_op, hp, hp, hs, SmallNets.reverses_comp]
  by_cases h1 : Agree (F.map g) s t
  · rw [if_pos h1, entry_orient (reverses g), entry_op, entry_op]
    by_cases h2 : Agree (F.map f) (pull (F.map g) (F.map_injective g) s)
        (pull (F.map g) (F.map_injective g) t)
    · rw [if_pos ((agree_comp_iff _ _ (F.map_injective g) s t).2 ⟨h1, h2⟩), if_pos h2,
        if_pos (agree_comm.1 h2), entry_orient, entry_orient, entry_orient]
      cases reverses g <;> cases reverses f <;> rfl
    · rw [if_neg fun h => h2 ((agree_comp_iff _ _ (F.map_injective g) s t).1 h).2, if_neg h2,
        if_neg fun h => h2 (agree_comm.1 h), ite_self]
  · rw [if_neg fun h => h1 ((agree_comp_iff _ _ (F.map_injective g) s t).1 h).1, if_neg h1]

theorem op_injective (f : Interval.Emb I J) : Function.Injective (F.op f) := fun x y h => by
  refine ext_entry fun a b => ?_
  have h' := amp_injective _ h
  have e1 := congrArg (fun T => entry T a b) h'
  have e2 := congrArg (fun T => entry T b a) h'
  simp only [entry_orient] at e1 e2
  cases hr : reverses f <;> simp [hr] at e1 e2
  exacts [e1, e2]

theorem tendsto_entry_op (f : Interval.Emb I J) (s t : Finset (F.carrier J))
    (x : (allOperators (F.Space I)).toStarSubalgebra) :
    Tendsto (fun y : (allOperators (F.Space I)).toStarSubalgebra => entry (F.op f y.1) s t)
      (comap toWOT (𝓝 (toWOT x))) (𝓝 (entry (F.op f x.1) s t)) := by
  simp only [entry_op, entry_orient]
  split_ifs
  exacts [tendsto_entry _ _ x, tendsto_entry _ _ x, tendsto_const_nhds]

theorem orient_one {X : Type} (r : Bool) : orient r (1 : GroupL2 X →L[ℂ] GroupL2 X) = 1 := by
  cases r
  · rfl
  · exact transpose_one conj_conj

/-- The net of all operators on the finite sets of sites. -/
def net : Net where
  alg K := { space := F.Space K, alg := allOperators (F.Space K) }
  map f :=
    { toFun := fun x => ⟨F.op f x.1, mem_allOperators _⟩
      map_add' := fun x y => Subtype.ext
        ((congrArg (amp _) (map_add (orient (reverses f)) x.1 y.1)).trans (map_add (amp _) _ _))
      map_smul' := fun c x => Subtype.ext
        ((congrArg (amp _) (map_smul (orient (reverses f)) c x.1)).trans
          (map_smul (amp _) _ _)) }
  map_one f := Subtype.ext ((congrArg (amp _) (orient_one _)).trans (map_one (amp _)))
  map_star f x := Subtype.ext <| (congrArg (amp _) (by
    cases reverses f
    · rfl
    · exact transpose_star conj_conj x.1)).trans (map_star (amp _) _)
  map_mul f hf x y := Subtype.ext <| (congrArg (amp _) (by
    rw [SmallNets.reverses_eq_false hf]
    rfl)).trans (map_mul (amp _) _ _)
  map_mul_rev f hf x y := Subtype.ext <| (congrArg (amp _) (by
    rw [SmallNets.reverses_eq_true hf]
    exact transpose_mul conj_conj x.1 y.1)).trans (map_mul (amp _) _ _)
  map_normal f := isNormalMap_of_entry _ (fun x => (norm_amp_le _ _).trans (norm_orient_le _ _))
    (F.tendsto_entry_op f)
  map_injective f _ _ h := Subtype.ext (F.op_injective f (congrArg Subtype.val h))
  map_id _ x := Subtype.ext (F.op_id x.1)
  map_comp g f x := Subtype.ext (F.op_comp g f x.1)

/-! ### Opposite intervals of a circle -/

variable {U : Interval} (j : Interval.Emb J U)

/-- The vacuum sector of a circle: the standard form of the algebra of one half. -/
abbrev vacuum (U : Interval) : StandardForm (F.net.alg U).alg := standard (Finset (F.carrier U))

/-- The space of the vacuum sector: pairs of configurations. -/
abbrev VacuumSpace (U : Interval) : Type :=
  GroupL2 (Finset (F.carrier U) × Finset (F.carrier U))

/-- The operators by which a subinterval of the half and its mirror image act. -/
def actions : Set (F.VacuumSpace U →L[ℂ] F.VacuumSpace U) :=
  Set.range (fun x => (F.vacuum U).rep (F.net.map j x)) ∪
    Set.range fun x => ((F.vacuum U).right (F.net.map j x)).unop

theorem mem_over_of_mem_image {T : Type} {V : Set T} {p : T ⊕ T} :
    p ∈ over V ↔ p ∈ Sum.inl '' V ∪ Sum.inr '' V := by
  cases p <;> simp [over]

/-- The interval acts from the left on its sites. -/
theorem rep_map (hj : j.IsPreserving) (x : (F.net.alg J).Elements) :
    (F.vacuum U).rep (F.net.map j x) = amp (splitLeft (F.map j) (F.map_injective j)) x.1 := by
  refine Eq.trans ?_ (amp_splitLeft _ _ _)
  show amp _ (amp _ (orient (reverses j) x.1)) = _
  rw [SmallNets.reverses_eq_false hj]
  rfl

/-- Its mirror image acts from the right. -/
theorem right_map (hj : j.IsPreserving) (x : (F.net.alg J).Elements) :
    ((F.vacuum U).right (F.net.map j x)).unop =
      amp (splitRight (F.map j) (F.map_injective j)) (transpose (conj _) x.1) := by
  refine Eq.trans ?_ (amp_splitRight _ _ _)
  show amp _ (transpose _ (amp _ (orient (reverses j) x.1))) = _
  rw [SmallNets.reverses_eq_false hj]
  rfl

/-- An interval and its mirror image act on the sites over the interval. -/
theorem isOn_of_mem (hj : j.IsPreserving) {g} (hg : g ∈ F.actions j) :
    IsOn (doubled _) (over (Set.range (F.map j))) g := by
  rcases hg with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact (congrArg (IsOn _ _) (F.rep_map j hj x)).mpr
      ((isOn_amp _ (fun s t => (splitLeft_fst _ _ s t).2) (splitLeft_snd _ _) _).mono
        fun p hp => mem_over_of_mem_image.2 (.inl hp))
  · exact (congrArg (IsOn _ _) (F.right_map j hj x)).mpr
      ((isOn_amp _ (fun s t => (splitRight_fst _ _ s t).2) (splitRight_snd _ _) _).mono
        fun p hp => mem_over_of_mem_image.2 (.inr hp))

/-- What commutes with both acts on the other sites. -/
theorem isOn_of_commute_actions (hj : j.IsPreserving)
    {z : F.VacuumSpace U →L[ℂ] F.VacuumSpace U} (hz : ∀ g ∈ F.actions j, g * z = z * g) :
    IsOn (doubled _) (over (Set.range (F.map j)))ᶜ z := by
  have h1 : IsOn (doubled _) (Sum.inl '' Set.range (F.map j))ᶜ z :=
    isOn_of_commute (splitLeft (F.map j) (F.map_injective j)) (splitLeft_fst _ _)
      (fun s t => (splitLeft_snd _ _ s t).2) fun x => by
        rw [← F.rep_map j hj ⟨x, mem_allOperators x⟩]
        exact hz _ (.inl ⟨_, rfl⟩)
  have h2 : IsOn (doubled _) (Sum.inr '' Set.range (F.map j))ᶜ z :=
    isOn_of_commute (splitRight (F.map j) (F.map_injective j)) (splitRight_fst _ _)
      (fun s t => (splitRight_snd _ _ s t).2) fun x => by
        have h := F.right_map j hj ⟨transpose (conj _) x, mem_allOperators _⟩
        rw [transpose_transpose conj_conj] at h
        rw [← h]
        exact hz _ (.inr ⟨_, rfl⟩)
  refine (h1.inter h2).mono fun p hp h => ?_
  exact (mem_over_of_mem_image.1 h).elim hp.1 hp.2

/-- The inclusion of a finite set of sites in both halves. -/
def both {T : Type} (C : Finset T) : C ⊕ C → T ⊕ T := Sum.map Subtype.val Subtype.val

theorem both_injective {T : Type} (C : Finset T) : Function.Injective (both C) :=
  Subtype.val_injective.sumMap Subtype.val_injective

theorem range_both {T : Type} (C : Finset T) : Set.range (both C) = over (C : Set T) := by
  ext (p | p) <;> simp [over, both]

/-- Pairs of configurations are split into their parts in a finite set of sites and the rest. -/
def splitBoth {T : Type} (C : Finset T) :
    Finset (C ⊕ C) × Finset {p : T ⊕ T // p ∉ Set.range (both C)} ≃ Finset T × Finset T :=
  (split (both C) (both_injective C)).trans (doubled T).symm

theorem splitBoth_fst {T : Type} (C : Finset T) (s t : Finset T × Finset T) :
    ((splitBoth C).symm s).1 = ((splitBoth C).symm t).1 ↔
      AgreeOn (doubled T) (over (C : Set T)) s t := by
  rw [← range_both]
  exact (pull_eq_iff _ (both_injective C) _ _).trans
    (Set.forall_mem_range (p := fun p => p ∈ doubled T s ↔ p ∈ doubled T t)).symm

theorem splitBoth_snd {T : Type} (C : Finset T) (s t : Finset T × Finset T) :
    ((splitBoth C).symm s).2 = ((splitBoth C).symm t).2 ↔
      AgreeOn (doubled T) (over (C : Set T))ᶜ s t := by
  rw [← range_both]
  exact split_symm_snd_eq_iff _ _ _ _

/-- **The index of opposite intervals**: the algebra of a subinterval and its mirror image has index
`16 ^ n` in what commutes with two other subintervals and their mirror images, when no site lies in
the first and in one of the others, and `n` sites lie in none. -/
theorem minimalIndex_actions {J₁ J₂ J₃ : Interval} {l : Interval.Emb J₁ U} {c : Interval.Emb J₂ U}
    {r : Interval.Emb J₃ U} (hl : l.IsPreserving) (hc : c.IsPreserving) (hr : r.IsPreserving)
    (h : ∀ p ∈ Set.range (F.map c), p ∉ Set.range (F.map l) ∧ p ∉ Set.range (F.map r))
    (C : Finset (F.carrier U)) (hC : ∀ p, p ∈ C ↔ p ∉ Set.range (F.map l) ∧
      p ∉ Set.range (F.map c) ∧ p ∉ Set.range (F.map r)) :
    minimalIndex (generated (F.actions c)) (generated (F.actions l ∪ F.actions r)).commutant =
      16 ^ C.card := by
  have : Nontrivial (F.VacuumSpace U) := ⟨delta (∅, ∅), 0, fun h => by
    have := norm_delta ((∅, ∅) : Finset (F.carrier U) × Finset (F.carrier U))
    rw [show delta _ = 0 from h, norm_zero] at this
    exact zero_ne_one this⟩
  have hgen : ∀ {G : Set (F.VacuumSpace U →L[ℂ] F.VacuumSpace U)} {z},
      z ∈ (generated G).commutant → ∀ g ∈ G, g * z = z * g :=
    fun hz g hg => mem_commutant_iff.1 hz g (subset_generated _ hg)
  -- elements of the three algebras
  have hunit : ∀ i j, IsOn (doubled _) (over (C : Set (F.carrier U))) (unit (splitBoth C) i j) :=
    fun i j => isOn_amp _ (fun s t => (splitBoth_fst C s t).2) (splitBoth_snd C) _
  have hN : ∀ z, (∀ g ∈ F.actions c, g * z = z * g) →
      IsOn (doubled _) (over (Set.range (F.map c)))ᶜ z := fun z hz =>
    F.isOn_of_commute_actions c hc hz
  have hM : ∀ {V : Set (F.carrier U)} {z}, (∀ p ∈ V, p ∉ Set.range (F.map l) ∧
      p ∉ Set.range (F.map r)) → IsOn (doubled _) (over V) z →
      z ∈ (generated (F.actions l ∪ F.actions r)).commutant := fun {V z} hV hz => by
    refine mem_commutant_generated_iff.2 fun g hg => ?_
    obtain ⟨W, hW, hg'⟩ : ∃ W, Disjoint W (over V) ∧ IsOn (doubled _) W g :=
      hg.elim (fun hg => ⟨_, Set.disjoint_left.2 fun p hp hp' => (hV _ hp').1 hp,
        F.isOn_of_mem l hl hg⟩) fun hg => ⟨_, Set.disjoint_left.2 fun p hp hp' =>
          (hV _ hp').2 hp, F.isOn_of_mem r hr hg⟩
    exact ⟨hg'.mul_comm hz hW, hg'.star.mul_comm hz hW⟩
  have hcN : ∀ z ∈ generated (F.actions c),
      z ∈ (generated (F.actions l ∪ F.actions r)).commutant ∧
        ∀ i j, unit (splitBoth C) i j * z = z * unit (splitBoth C) i j := fun z hz => by
    refine ⟨generated_le (fun g hg => hM h (F.isOn_of_mem c hc hg)) hz, fun i j => ?_⟩
    have hu : unit (splitBoth C) i j ∈ (generated (F.actions c)).commutant := by
      refine mem_commutant_generated_iff.2 fun g hg => ?_
      have hg' := F.isOn_of_mem c hc hg
      have hd : Disjoint (over (Set.range (F.map c))) (over (C : Set (F.carrier U))) :=
        Set.disjoint_left.2 fun p hp hp' => ((hC _).1 hp').2.1 hp
      exact ⟨hg'.mul_comm (hunit i j) hd, hg'.star.mul_comm (hunit i j) hd⟩
    exact (mem_commutant_iff.1 hu z hz).symm
  have hMN : ∀ z, z ∈ (generated (F.actions l ∪ F.actions r)).commutant →
      (∀ i j, unit (splitBoth C) i j * z = z * unit (splitBoth C) i j) →
      IsOn (doubled _) (over (Set.range (F.map c))) z := fun z hz hu => by
    have h1 := F.isOn_of_commute_actions l hl fun g hg => hgen hz g (.inl hg)
    have h2 := F.isOn_of_commute_actions r hr fun g hg => hgen hz g (.inr hg)
    have h3 : IsOn (doubled _) (over (C : Set (F.carrier U)))ᶜ z :=
      isOn_of_commute (splitBoth C) (splitBoth_fst C) (fun s t => (splitBoth_snd C s t).2)
        fun x => by
          rw [amp_eq_sum]
          simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, hu]
    refine ((h1.inter h2).inter h3).mono fun p hp => ?_
    by_contra hp'
    exact hp.2 ((hC _).2 ⟨hp.1.1, hp', hp.1.2⟩)
  have hidx := (isMatrixUnitsOf_unit (splitBoth C)).minimalIndex_eq_sq_card
    (N := generated (F.actions c)) (M := (generated (F.actions l ∪ F.actions r)).commutant)
    (fun i j => hM (fun p hp => ⟨((hC p).1 hp).1, ((hC p).1 hp).2.2⟩) (hunit i j))
    (fun z => ⟨hcN z, fun hz => by
      rw [← VonNeumannAlgebra.commutant_commutant (generated (F.actions c))]
      exact mem_commutant_iff.2 fun w hw =>
        (hN w (hgen hw)).mul_comm (hMN z hz.1 hz.2) disjoint_compl_left⟩)
    fun z hz hz' => by
      have h1 := (hMN z (hcN z hz).1 (hcN z hz).2).inter (hN z (hgen hz'))
      rw [Set.inter_compl_self] at h1
      exact h1.exists_eq_smul_one
  rw [hidx, Fintype.card_finset, Fintype.card_sum, Fintype.card_coe]
  push_cast
  rw [← pow_mul, show (16 : ℝ≥0∞) = 2 ^ 4 by norm_num, ← pow_mul]
  congr 1
  ring

end Sites

end FurtherNotions.SiteNet
