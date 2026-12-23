/-
The prefactorization algebra on the line of a monoid algebra.
-/
import Canon.FieldTheory.Prefactorization
import Mathlib.Data.Finset.Sort
import Mathlib.Data.EReal.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The prefactorization algebra of a monoid algebra

A finite configuration of points labelled by a monoid has, on each interval, the product of its
labels read from left to right. Configurations in an open of the line are identified when they
agree on all intervals with end points outside the open: on an interval a configuration is then
one element of the monoid, on an open one for each component. Their linear combinations form the
prefactorization algebra of the monoid algebra.

## Main definitions

* `PrefactorizationAlgebra.MonoidLine.Class`: configurations in an open up to that identification.
* `PrefactorizationAlgebra.MonoidLine.algebra`: the prefactorization algebra, in degree zero.
-/

open CategoryTheory TopologicalSpace

noncomputable section

namespace PrefactorizationAlgebra.MonoidLine

variable {G : Type} [Monoid G]

/-- The product of the labels of a finite set of reals, from left to right. -/
def word (S : Finset ℝ) (f : ℝ → G) : G := ((S.sort (· ≤ ·)).map f).prod

theorem word_congr {S : Finset ℝ} {f g : ℝ → G} (h : ∀ t ∈ S, f t = g t) : word S f = word S g :=
  congrArg List.prod (List.map_congr_left fun t ht => h t ((Finset.mem_sort _).1 ht))

theorem word_eq_one {S : Finset ℝ} {f : ℝ → G} (h : ∀ t ∈ S, f t = 1) : word S f = 1 :=
  List.prod_eq_one fun x hx => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    exact h t ((Finset.mem_sort _).1 ht)

/-- The word splits at each point of the set. -/
theorem word_split {S : Finset ℝ} (f : ℝ → G) {s : ℝ} (hs : s ∈ S) :
    word S f = word (S.filter (· < s)) f * f s * word (S.filter (s < ·)) f := by
  have h : S.sort (· ≤ ·) =
      (S.filter (· < s)).sort (· ≤ ·) ++ s :: (S.filter (s < ·)).sort (· ≤ ·) := by
    refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ h h' => le_antisymm h h')
      (Finset.pairwise_sort _ _) ?_ ?_
    · refine List.pairwise_append.2 ⟨Finset.pairwise_sort _ _,
        List.pairwise_cons.2 ⟨fun t ht => ?_, Finset.pairwise_sort _ _⟩, fun t ht u hu => ?_⟩
      · exact ((Finset.mem_filter.1 ((Finset.mem_sort _).1 ht)).2).le
      · have ht' := (Finset.mem_filter.1 ((Finset.mem_sort _).1 ht)).2.le
        rcases List.mem_cons.1 hu with rfl | hu
        · exact ht'
        · exact ht'.trans (Finset.mem_filter.1 ((Finset.mem_sort _).1 hu)).2.le
    · refine List.perm_of_nodup_nodup_toFinset_eq (Finset.sort_nodup _ _) ?_ ?_
      · refine List.nodup_append.2 ⟨Finset.sort_nodup _ _,
          List.nodup_cons.2 ⟨fun h => ?_, Finset.sort_nodup _ _⟩, fun t ht u hu e => ?_⟩
        · exact lt_irrefl s (Finset.mem_filter.1 ((Finset.mem_sort _).1 h)).2
        · subst e
          have ht' := (Finset.mem_filter.1 ((Finset.mem_sort _).1 ht)).2
          rcases List.mem_cons.1 hu with rfl | hu
          · exact lt_irrefl t ht'
          · exact lt_asymm ht' (Finset.mem_filter.1 ((Finset.mem_sort _).1 hu)).2
      · ext t
        simp only [List.mem_toFinset, Finset.mem_sort, List.mem_append, List.mem_cons,
          Finset.mem_filter]
        rcases lt_trichotomy t s with h | h | h
        · simp [h, h.ne, h.not_gt]
        · subst h; simp [hs]
        · simp [h, h.ne', h.not_gt]
  simp only [word, h, List.map_append, List.map_cons, List.prod_append, List.prod_cons, _root_.mul_assoc]

/-- Points with trivial label do not contribute. -/
theorem word_mono {S T : Finset ℝ} {f : ℝ → G} (hST : S ⊆ T) (h : ∀ t ∈ T, t ∉ S → f t = 1) :
    word T f = word S f := by
  induction hn : S.card using Nat.strong_induction_on generalizing S T with
  | _ k ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
    · rw [word_eq_one fun t ht => h t ht (by simp)]
      simp [word]
    · rw [word_split f hs, word_split f (hST hs)]
      have hlt : ∀ P : ℝ → Prop, ∀ [DecidablePred P], ¬P s →
          word (T.filter P) f = word (S.filter P) f := fun P _ hP => by
        have hsub : S.filter P ⊂ S := Finset.filter_ssubset.2 ⟨s, hs, hP⟩
        refine ih _ (hn ▸ Finset.card_lt_card hsub) (Finset.filter_subset_filter P hST)
          (fun t ht ht' => ?_) rfl
        exact h t (Finset.mem_filter.1 ht).1 fun hS => ht' (Finset.mem_filter.2
            ⟨hS, (Finset.mem_filter.1 ht).2⟩)
      rw [hlt (· < s) (lt_irrefl s), hlt (s < ·) (lt_irrefl s)]

/-- A point lies in at most one of two disjoint opens. -/
theorem notMem_of_disjoint {U V : Opens ℝ} (hd : Disjoint U V) {t : ℝ} (hU : t ∈ U) : t ∉ V :=
  fun hV => Set.disjoint_left.1 (show Disjoint (U : Set ℝ) V by
    rw [Set.disjoint_iff_inter_eq_empty]
    exact_mod_cast congrArg SetLike.coe (disjoint_iff.1 hd)) hU hV

variable (G) in
/-- A finite configuration in an open of the line, labelled by the monoid. -/
structure Config (U : Opens ℝ) where
  /-- The points. -/
  points : Finset ℝ
  /-- The labels. -/
  label : ℝ → G
  label_eq_one : ∀ t ∉ points, label t = 1
  points_mem : ∀ t ∈ points, t ∈ U

variable {U V W : Opens ℝ}

/-- The product of the labels between two extended reals. -/
def Config.value (c : Config G U) (a b : EReal) : G :=
  word (c.points.filter fun t : ℝ => a < (t : EReal) ∧ (t : EReal) < b) c.label

/-- An end point outside an open. -/
def Outside (U : Opens ℝ) (a : EReal) : Prop := ∀ t : ℝ, (t : EReal) = a → t ∉ U

theorem Outside.mono {a : EReal} (h : Outside W a) (hU : U ≤ W) : Outside U a :=
  fun t ht hmem => h t ht (hU hmem)

/-- Configurations agree when they agree on all intervals with end points outside the open. -/
instance configSetoid (U : Opens ℝ) : Setoid (Config G U) where
  r c c' := ∀ a b, Outside U a → Outside U b → c.value a b = c'.value a b
  iseqv := ⟨fun _ _ _ _ _ => rfl, fun h a b ha hb => (h a b ha hb).symm,
    fun h h' a b ha hb => (h a b ha hb).trans (h' a b ha hb)⟩

variable (G) in
/-- The classes of configurations. -/
def Class (U : Opens ℝ) : Type := Quotient (configSetoid (G := G) U)

/-- A configuration in a larger open. -/
def Config.extend (h : U ≤ V) (c : Config G U) : Config G V :=
  ⟨c.points, c.label, c.label_eq_one, fun t ht => h (c.points_mem t ht)⟩

/-- The union of two configurations in disjoint opens. -/
def Config.mul (hU : U ≤ W) (hV : V ≤ W) (c : Config G U) (d : Config G V) : Config G W :=
  ⟨c.points ∪ d.points, fun t => c.label t * d.label t,
    fun t ht => by
      rw [Finset.mem_union, not_or] at ht
      rw [c.label_eq_one t ht.1, d.label_eq_one t ht.2, _root_.one_mul],
    fun t ht => (Finset.mem_union.1 ht).elim (fun h => hU (c.points_mem t h))
      fun h => hV (d.points_mem t h)⟩

/-- Labels of configurations in disjoint opens commute. -/
theorem label_comm (hd : Disjoint U V) (c : Config G U) (d : Config G V) (t : ℝ) :
    c.label t * d.label t = d.label t * c.label t := by
  by_cases h : t ∈ c.points
  · rw [d.label_eq_one t fun h' => notMem_of_disjoint hd (c.points_mem t h) (d.points_mem t h'),
      _root_.one_mul, _root_.mul_one]
  · rw [c.label_eq_one t h, _root_.one_mul, _root_.mul_one]

theorem value_mul_comm (hd : Disjoint U V) (hU : U ≤ W) (hV : V ≤ W) (c : Config G U)
    (d : Config G V) (a b : EReal) :
    (c.mul hU hV d).value a b = (d.mul hV hU c).value a b := by
  simp only [Config.value, Config.mul, Finset.union_comm c.points]
  exact word_congr fun t _ => label_comm hd c d t

/-- The value of a union depends on each part only through its class. -/
theorem value_mul_congr (hd : Disjoint U V) (hU : U ≤ W) (hV : V ≤ W) {c c' : Config G U}
    (h : c ≈ c') (d : Config G V) : ∀ {a b : EReal}, Outside U a → Outside U b →
      (c.mul hU hV d).value a b = (c'.mul hU hV d).value a b := by
  intro a b
  induction hn : (d.points.filter fun t : ℝ => a < (t : EReal) ∧ (t : EReal) < b).card using
    Nat.strong_induction_on generalizing a b with
  | _ k ih =>
    intro ha hb
    rcases (d.points.filter fun t : ℝ => a < (t : EReal) ∧ (t : EReal) < b).eq_empty_or_nonempty
      with he | ⟨s, hs⟩
    · have key : ∀ e : Config G U, (e.mul hU hV d).value a b = e.value a b := fun e => by
        simp only [Config.value, Config.mul]
        refine (word_mono (S := e.points.filter fun t : ℝ => a < (t : EReal) ∧ (t : EReal) < b)
          (Finset.filter_subset_filter _ Finset.subset_union_left) fun t ht ht' => ?_).trans
          (word_congr fun t ht => ?_)
        · have hte : t ∉ e.points := fun h => ht' (by
            simp only [Finset.mem_filter] at ht ⊢
            exact ⟨h, ht.2⟩)
          have htd : t ∉ d.points := fun h => by
            have : t ∈ d.points.filter fun t : ℝ => a < (t : EReal) ∧ (t : EReal) < b :=
              Finset.mem_filter.2 ⟨h, (Finset.mem_filter.1 ht).2⟩
            rw [he] at this
            exact Finset.notMem_empty t this
          show e.label t * d.label t = 1
          rw [e.label_eq_one t hte, d.label_eq_one t htd, _root_.one_mul]
        · show e.label t * d.label t = e.label t
          rw [d.label_eq_one t fun h' => notMem_of_disjoint hd (e.points_mem t (Finset.mem_filter.1 ht).1) (d.points_mem t h'), _root_.mul_one]
      rw [key, key]
      exact h a b ha hb
    · obtain ⟨hsd, has, hsb⟩ := Finset.mem_filter.1 hs
      have hsU : Outside U s := fun t ht hmem => notMem_of_disjoint hd (hmem) ((EReal.coe_eq_coe_iff.1 ht) ▸ d.points_mem s hsd)
      have split : ∀ e : Config G U, (e.mul hU hV d).value a b =
          (e.mul hU hV d).value a s * d.label s * (e.mul hU hV d).value s b := fun e => by
        have hse : s ∉ e.points := fun h' => notMem_of_disjoint hd (e.points_mem s h') (d.points_mem s hsd)
        simp only [Config.value, Config.mul]
        rw [word_split _ (Finset.mem_filter.2 ⟨Finset.mem_union_right _ hsd, has, hsb⟩),
          Finset.filter_filter, Finset.filter_filter]
        congr 1
        · congr 1
          · congr 1
            refine Finset.filter_congr fun t _ => ?_
            constructor
            · exact fun h' => ⟨h'.1.1, EReal.coe_lt_coe_iff.2 h'.2⟩
            · exact fun h' => ⟨⟨h'.1, h'.2.trans hsb⟩, EReal.coe_lt_coe_iff.1 h'.2⟩
          · show e.label s * d.label s = d.label s
            rw [e.label_eq_one s hse, _root_.one_mul]
        · congr 1
          refine Finset.filter_congr fun t _ => ?_
          constructor
          · exact fun h' => ⟨EReal.coe_lt_coe_iff.2 h'.2, h'.1.2⟩
          · exact fun h' => ⟨⟨has.trans h'.1, h'.2⟩, EReal.coe_lt_coe_iff.1 h'.1⟩
      have h₁ : (d.points.filter fun t : ℝ => a < (t : EReal) ∧ (t : EReal) < s).card < k := by
        rw [← hn]
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun t ht => ?_).2 ⟨s, hs,
          fun h' => lt_irrefl (s : EReal) (Finset.mem_filter.1 h').2.2⟩)
        obtain ⟨ht, h', h''⟩ := Finset.mem_filter.1 ht
        exact Finset.mem_filter.2 ⟨ht, h', h''.trans hsb⟩
      have h₂ : (d.points.filter fun t : ℝ => (s : EReal) < (t : EReal) ∧ (t : EReal) < b).card < k := by
        rw [← hn]
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun t ht => ?_).2 ⟨s, hs,
          fun h' => lt_irrefl (s : EReal) (Finset.mem_filter.1 h').2.1⟩)
        obtain ⟨ht, h', h''⟩ := Finset.mem_filter.1 ht
        exact Finset.mem_filter.2 ⟨ht, has.trans h', h''⟩
      rw [split, split, ih _ h₁ rfl ha hsU, ih _ h₂ rfl hsU hb]

/-- The class of a configuration in a larger open. -/
def Class.extend (h : U ≤ V) : Class G U → Class G V :=
  Quotient.map' (Config.extend h) fun _ _ hc a b ha hb => hc a b (ha.mono h) (hb.mono h)

/-- The union of classes in disjoint opens. -/
def Class.mul (hU : U ≤ W) (hV : V ≤ W) (hd : Disjoint U V) :
    Class G U → Class G V → Class G W :=
  Quotient.map₂ (Config.mul hU hV) fun c c' hc d d' hd' a b ha hb => by
    rw [value_mul_congr hd hU hV hc d (ha.mono hU) (hb.mono hU), value_mul_comm hd hU hV,
      value_mul_congr hd.symm hV hU hd' c' (ha.mono hV) (hb.mono hV), value_mul_comm hd.symm hV hU]

variable (G) in
/-- The class of the empty configuration. -/
def Class.empty : Class G ⊥ := Quotient.mk _ ⟨∅, fun _ => 1, fun _ _ => rfl, by simp⟩

/-- Linear combinations of classes, in degree zero. -/
def values (G : Type) [Monoid G] (U : Opens ℝ) (p : ℤ) : Submodule ℝ (Class G U →₀ ℝ) where
  carrier := {x | p ≠ 0 → x = 0}
  add_mem' hx hy hp := by rw [hx hp, hy hp, add_zero]
  zero_mem' _ := rfl
  smul_mem' t x hx hp := by rw [hx hp, smul_zero]

/-- The product of linear combinations. -/
def mulLinear (hU : U ≤ W) (hV : V ≤ W) (hd : Disjoint U V) :
    (Class G U →₀ ℝ) →ₗ[ℝ] (Class G V →₀ ℝ) →ₗ[ℝ] (Class G W →₀ ℝ) :=
  Finsupp.linearCombination ℝ fun x => Finsupp.lmapDomain ℝ ℝ (Class.mul hU hV hd x)

theorem mulLinear_single (hU : U ≤ W) (hV : V ≤ W) (hd : Disjoint U V) (x : Class G U)
    (y : Class G V) (s t : ℝ) :
    mulLinear hU hV hd (Finsupp.single x s) (Finsupp.single y t) =
      Finsupp.single (Class.mul hU hV hd x y) (s * t) := by
  simp [mulLinear, Finsupp.linearCombination_single, Finsupp.mapDomain_single]

theorem mulLinear_mem (hU : U ≤ W) (hV : V ≤ W) (hd : Disjoint U V) {p q r : ℤ} (hr : p + q = r)
    (x : values G U p) (y : values G V q) : mulLinear hU hV hd x.1 y.1 ∈ values G W r := fun h => by
  by_cases hp : p = 0
  · rw [y.2 (by omega), map_zero]
  · rw [x.2 hp, map_zero, LinearMap.zero_apply]

/-- The product in given degrees. -/
def product (hU : U ≤ W) (hV : V ≤ W) (hd : Disjoint U V) {p q r : ℤ} (hr : p + q = r) :
    values G U p →ₗ[ℝ] values G V q →ₗ[ℝ] values G W r :=
  LinearMap.mk₂ ℝ (fun x y => ⟨mulLinear hU hV hd x.1 y.1, mulLinear_mem hU hV hd hr x y⟩)
    (fun _ _ _ => by ext1; simp) (fun _ _ _ => by ext1; simp)
    (fun _ _ _ => by ext1; simp) (fun _ _ _ => by ext1; simp)

/-- The complex of an open, with zero differential. -/
def complex (G : Type) [Monoid G] (U : Opens ℝ) : CochainComplex (ModuleCat.{0} ℝ) ℤ :=
  CochainComplex.of (fun p => ModuleCat.of ℝ (values G U p)) (fun _ => 0) (fun _ => by simp)

theorem complex_d (U : Opens ℝ) (p q : ℤ) : (complex G U).d p q = 0 := by
  by_cases h : p + 1 = q
  · subst h; simp [complex, CochainComplex.of_d]; rfl
  · exact HomologicalComplex.shape _ _ _ h

/-- The map of an inclusion. -/
def extendHom (h : U ≤ V) : complex G U ⟶ complex G V where
  f p := ModuleCat.ofHom ((Finsupp.lmapDomain ℝ ℝ (Class.extend h)).restrict
    fun x (hx : x ∈ values G U p) hp => by rw [hx hp, map_zero])
  comm' i j _ := by
    rw [complex_d, complex_d]
    exact Limits.comp_zero.trans Limits.zero_comp.symm

/-- The prefactorization algebra of a monoid algebra on the line. -/
def algebra (G : Type) [Monoid G] : PrefactorizationAlgebra.{0} ℝ ℝ where
  obj := complex G
  extend := extendHom
  extend_refl U := by
    ext p x : 3
    refine Subtype.ext ?_
    change Finsupp.lmapDomain ℝ ℝ (Class.extend le_rfl) x.1 = x.1
    rw [show (Class.extend le_rfl : Class G U → Class G U) = id from
      funext fun c => Quotient.inductionOn c fun _ => rfl]
    simp
  extend_trans {U V W} h h' := by
    ext p x : 3
    refine Subtype.ext ?_
    change Finsupp.lmapDomain ℝ ℝ (Class.extend h') (Finsupp.lmapDomain ℝ ℝ (Class.extend h) x.1) =
      Finsupp.lmapDomain ℝ ℝ (Class.extend (h.trans h')) x.1
    rw [← LinearMap.comp_apply, ← Finsupp.lmapDomain_comp]
    exact congrArg (fun f => Finsupp.lmapDomain ℝ ℝ f x.1)
      (funext fun c => Quotient.inductionOn c fun _ => rfl)
  mul := product
  one := ⟨Finsupp.single (Class.empty G) 1,
    fun h => absurd rfl h⟩
  d_mul := by
    intro U V W hU hV h p q r hr a b
    simp [complex_d]
    refine Subtype.ext ?_
    change (0 : Class G W →₀ ℝ) = mulLinear hU hV h 0 b.1
    simp
  extend_mul {U V W W'} hU hV h hW {p q r} hr a b := by
    refine Subtype.ext ?_
    change Finsupp.lmapDomain ℝ ℝ (Class.extend hW) (mulLinear hU hV h a.1 b.1) =
      mulLinear (hU.trans hW) (hV.trans hW) h a.1 b.1
    induction a.1 using Finsupp.induction_linear with
    | zero => simp
    | add => simp_all [map_add]
    | single x s =>
      induction b.1 using Finsupp.induction_linear with
      | zero => simp
      | add => simp_all [map_add]
      | single y t =>
        rw [mulLinear_single, mulLinear_single, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
        exact congrArg (Finsupp.single · _) (Quotient.inductionOn₂ x y fun _ _ => rfl)
  mul_extend {U' U V' V W} hU' hV' hU hV h {p q r} hr a b := by
    refine Subtype.ext ?_
    change mulLinear hU hV h (Finsupp.lmapDomain ℝ ℝ (Class.extend hU') a.1)
        (Finsupp.lmapDomain ℝ ℝ (Class.extend hV') b.1) =
      mulLinear (hU'.trans hU) (hV'.trans hV) (h.mono hU' hV') a.1 b.1
    induction a.1 using Finsupp.induction_linear with
    | zero => simp
    | add => simp_all [map_add]
    | single x s =>
      induction b.1 using Finsupp.induction_linear with
      | zero => simp
      | add => simp_all [map_add]
      | single y t =>
        simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, mulLinear_single]
        exact congrArg (Finsupp.single · _) (Quotient.inductionOn₂ x y fun _ _ => rfl)
  mul_comm {U V W} hU hV h {p q r} hr a b := by
    by_cases hp : p = 0
    · subst hp
      refine Eq.trans ?_ (one_smul ℤˣ _).symm |>.trans (by rw [zero_mul, Int.negOnePow_zero])
      refine Subtype.ext ?_
      change mulLinear hU hV h a.1 b.1 = mulLinear hV hU h.symm b.1 a.1
      induction a.1 using Finsupp.induction_linear with
      | zero => simp
      | add => simp_all [map_add]
      | single x s =>
        induction b.1 using Finsupp.induction_linear with
        | zero => simp
        | add => simp_all [map_add]
        | single y t =>
          rw [mulLinear_single, mulLinear_single, _root_.mul_comm s t]
          refine congrArg (Finsupp.single · _) (Quotient.inductionOn₂ x y fun c d => ?_)
          exact Quotient.sound fun a b _ _ => value_mul_comm h hU hV c d a b
    · obtain rfl : a = 0 := Subtype.ext (a.2 hp)
      simp
      refine Subtype.ext ?_
      change mulLinear hU hV h 0 b.1 = 0
      simp
  mul_assoc {U V W S S' T} hU hV hUV hV' hW hVW hS hWT hSW hUT hS' hUS' {p q r pq qr t}
      hpq hqr ht a b c := by
    refine Subtype.ext ?_
    change mulLinear hS hWT hSW (mulLinear hU hV hUV a.1 b.1) c.1 =
      mulLinear hUT hS' hUS' a.1 (mulLinear hV' hW hVW b.1 c.1)
    induction a.1 using Finsupp.induction_linear with
    | zero => simp
    | add => simp_all [map_add]
    | single x s =>
      induction b.1 using Finsupp.induction_linear with
      | zero => simp
      | add => simp_all [map_add]
      | single y u =>
        induction c.1 using Finsupp.induction_linear with
        | zero => simp
        | add => simp_all [map_add]
        | single z v =>
          simp only [mulLinear_single, _root_.mul_assoc]
          refine congrArg (Finsupp.single · _) (Quotient.inductionOn₃ x y z fun c d e => ?_)
          refine Quotient.sound fun a b _ _ => ?_
          simp only [Config.value, Config.mul, Finset.union_assoc, _root_.mul_assoc]
  one_mul {U W} hU {p} a := by
    refine Subtype.ext ?_
    change mulLinear bot_le hU disjoint_bot_left (Finsupp.single (Class.empty G) 1) a.1 =
      Finsupp.lmapDomain ℝ ℝ (Class.extend hU) a.1
    induction a.1 using Finsupp.induction_linear with
    | zero => simp
    | add => simp_all [map_add]
    | single x s =>
      rw [mulLinear_single, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, _root_.one_mul]
      refine congrArg (Finsupp.single · _) (Quotient.inductionOn x fun c => ?_)
      refine Quotient.sound fun a b _ _ => ?_
      simp [Config.value, Config.mul, Config.extend]

end PrefactorizationAlgebra.MonoidLine
