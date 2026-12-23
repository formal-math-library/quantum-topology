/-
The substitution for chords commutes with gluing.
-/
import Canon.Lemmas.StrandChord.Substitution.Pull

/-!
# The substitution for chords and gluing

An element that can take the place of a chord changes its sign when one of its strands is turned
upside down, as a chord does (`StrandChord.IsChordValue.glue_turn`): this is the rule for a cap
applied to the element with a strand doubled.  Hence putting it in the place of the chords
commutes with every gluing of strands, turned or not (`StrandChord.glue_subst`).
-/

noncomputable section

namespace StrandChord

open CompletedChordAlgebra GradedCompletion Diagram

variable {R : Type*} [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
  {a : CompletedChordAlgebra R (Fin 2)}

/-- Strands that all are the only pieces of themselves. -/
abbrev selfGlue (μ : Type*) : μ → μ × ℕ := fun s => (s, 0)

/-- The only pieces of the strands themselves are different. -/
theorem selfGlue_injective (μ : Type*) : Function.Injective (selfGlue μ) :=
  fun _ _ h => (Prod.mk.inj h).1

/-- A gluing that turns strands is a turning of these strands followed by the gluing without
turns. -/
theorem glue_eq_glue_turn {p : ι → κ × ℕ} (hp : Function.Injective p) (r : ι → Bool)
    (x : CompletedChordAlgebra R ι) :
    glue R p r x = glue R p (fun _ => false) (glue R (selfGlue ι) r x) :=
  (CompletedChordAlgebra.glue_glue R (selfGlue_injective ι) hp r _ hp (fun _ => rfl)
    (fun _ _ _ hlt => Or.inl hlt) (fun _ => (Bool.xor_false _).symm) x).symm

/-- Turning the second strand of `a` changes its sign. -/
theorem IsChordValue.glue_turn_snd (h : IsChordValue a) :
    glue R (selfGlue (Fin 2)) ![false, true] a = -a := by
  let p : Fin 3 → Fin 2 × ℕ := ![(0, 0), (1, 0), (1, 1)]
  let r : Fin 3 → Bool := ![false, false, true]
  have hp : Function.Injective p := by decide
  have hc : IsCap p r (1 : Fin 3) 2 :=
    { fst_eq := rfl
      snd_lt := Nat.zero_lt_one
      up := rfl
      down := rfl
      between := fun b => by fin_cases b <;> simp [p] }
  have hcap := glue_pull_mul_of_isCap R hp hc (f := ![some 0, some 1, some 1]) rfl a 1
  have e0 : (fun b : Fin 3 => if b = 1 ∨ b = 2 then none
      else (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) b) = ![some 0, none, none] :=
    funext (by decide)
  rw [mul_one, mul_one, e0,
    h.pull_eq_zero_of_forall_ne (![some 0, none, none] : Fin 3 → Option (Fin 2)) (by decide),
    map_zero, h.double, map_add] at hcap
  have f1 : ∀ k i, (![some 0, some 1, none] : Fin 3 → Option (Fin 2)) k = some i ↔
      (![0, 1] : Fin 2 → Fin 3) i = k := by decide
  have f2 : ∀ k i, (![some 0, none, some 1] : Fin 3 → Option (Fin 2)) k = some i ↔
      (![0, 2] : Fin 2 → Fin 3) i = k := by decide
  rw [glue_pull_of_injective f1 hp, glue_pull_of_injective f2 hp] at hcap
  have e1 : (fun s => p ((![0, 1] : Fin 2 → Fin 3) s)) = selfGlue (Fin 2) := funext (by decide)
  have e2 : (fun s => r ((![0, 1] : Fin 2 → Fin 3) s)) = fun _ => false := funext (by decide)
  have e3 : glue R (fun s => p ((![0, 2] : Fin 2 → Fin 3) s))
      (fun s => r ((![0, 2] : Fin 2 → Fin 3) s)) a =
      glue R (selfGlue (Fin 2)) ![false, true] a :=
    glue_congr_of_supportedOn (p := selfGlue (Fin 2))
      (q := fun s => p ((![0, 2] : Fin 2 → Fin 3) s)) (r := ![false, true])
      (r' := fun s => r ((![0, 2] : Fin 2 → Fin 3) s)) (S := Set.univ)
      (selfGlue_injective _) (by decide) (fun b _ => by fin_cases b <;> rfl)
      (fun _ _ _ _ _ hlt => absurd hlt (lt_irrefl 0)) (fun b _ => by fin_cases b <;> rfl)
      fun _ => ChordAlgebra.mem_supportedOn_univ _
  rw [e1, e2, e3, glue_self R (fun _ : Fin 2 => 0)] at hcap
  exact eq_neg_of_add_eq_zero_right hcap

/-- Turning strands of `a` multiplies it by `-1` for each turned strand. -/
theorem IsChordValue.glue_turn (h : IsChordValue a) (t : Fin 2 → Bool) :
    glue R (selfGlue (Fin 2)) t a =
      ((if t 0 = true then -1 else 1) * (if t 1 = true then -1 else 1) : ℤ) • a := by
  have hinj := selfGlue_injective (Fin 2)
  have hswap : glue R (selfGlue (Fin 2)) ![true, false] a = -a := by
    have f : ∀ k i, (![some 1, some 0] : Fin 2 → Option (Fin 2)) k = some i ↔
        (![1, 0] : Fin 2 → Fin 2) i = k := by decide
    have e : glue R (selfGlue (Fin 2)) ![true, false] (pull R ![some 1, some 0] a) =
        pull R ![some 1, some 0] (glue R (selfGlue (Fin 2)) ![false, true] a) := by
      rw [glue_pull_of_injective f hinj, pull_glue_of_injective f hinj]
      exact glue_congr_of_supportedOn (S := Set.univ)
        (p := fun s => ((![1, 0] : Fin 2 → Fin 2) (selfGlue (Fin 2) s).1, (selfGlue (Fin 2) s).2))
        (q := fun s => selfGlue (Fin 2) ((![1, 0] : Fin 2 → Fin 2) s))
        (r := ![false, true]) (r' := fun s => (![true, false] : Fin 2 → Bool) ((![1, 0] : Fin 2 → Fin 2) s))
        (by decide) (by decide) (fun _ _ => rfl)
        (fun _ _ _ _ _ hlt => hlt) (fun b _ => by fin_cases b <;> rfl)
        fun _ => ChordAlgebra.mem_supportedOn_univ _
    rwa [h.symm, h.glue_turn_snd, map_neg, h.symm] at e
  have hboth : glue R (selfGlue (Fin 2)) ![true, true] a = a := by
    have e := CompletedChordAlgebra.glue_glue R hinj hinj ![false, true] ![true, false] hinj
      (t := ![true, true]) (fun _ => rfl) (fun _ _ _ hlt => Or.inl hlt) (by decide) a
    rwa [h.glue_turn_snd, map_neg, hswap, neg_neg, eq_comm] at e
  obtain ⟨b, c, rfl⟩ : ∃ b c : Bool, t = ![b, c] :=
    ⟨t 0, t 1, funext fun i => by fin_cases i <;> rfl⟩
  cases b <;> cases c
  · have e : (![false, false] : Fin 2 → Bool) = fun _ => false := funext (by decide)
    rw [e, glue_self R (fun _ : Fin 2 => 0)]
    simp
  · rw [h.glue_turn_snd]; simp
  · rw [hswap]; simp
  · rw [hboth]; simp

/-- Turning short strands multiplies the copy on a chord by `-1` for each turned end. -/
theorem glue_turn_place (h : IsChordValue a) {Q : Finset (ι × ℕ)} {x y : ι × ℕ} (hx : x ∈ Q)
    (hy : y ∈ Q) (hxy : x ≠ y) (r : ι → Bool) :
    glue R (selfGlue ↥Q) (fun z => r z.1.1) (place a Q s(x, y)) =
      ((if r x.1 = true then -1 else 1) * (if r y.1 = true then -1 else 1) : ℤ) •
        place a Q s(x, y) := by
  let e : Fin 2 → ↥Q := ![⟨x, hx⟩, ⟨y, hy⟩]
  have hf : ∀ w i, pairOn x y (w : ↥Q).1 = some i ↔ e i = w := fun w i => by
    rw [pairOn_eq_some_iff hxy]
    fin_cases i <;> simp [e, Subtype.ext_iff]
  have he : Function.Injective e := fun i j hij => Option.some_injective _
    (((hf (e j) i).mpr hij).symm.trans ((hf (e j) j).mpr rfl))
  rw [place_mk h, glue_pull_of_injective hf (selfGlue_injective _)]
  have e1 : glue R (fun s => selfGlue ↥Q (e s)) (fun s => r (e s).1.1) a =
      pull R (fun z : ↥Q => pairOn x y z.1)
        (glue R (selfGlue (Fin 2)) (fun s => r (e s).1.1) a) := by
    rw [pull_glue_of_injective hf (selfGlue_injective _)]
  rw [e1, h.glue_turn, map_zsmul]
  rfl

/-- Turning short strands multiplies the product of the copies by `-1` for each turned end. -/
theorem glue_turn_substProd (h : IsChordValue a) (Q : Finset (ι × ℕ)) (r : ι → Bool)
    {S : Finset (Sym2 (ι × ℕ))} (hS : Raw.IsValid S) (hQ : Raw.points S ⊆ Q) :
    glue R (selfGlue ↥Q) (fun z => r z.1.1) (substProd a Q S) =
      ((-1) ^ ((Raw.points S).filter (fun z => r z.1 = true)).card : ℤ) • substProd a Q S := by
  induction S using Finset.induction_on with
  | empty =>
    rw [substProd_empty, CompletedChordAlgebra.glue_one (selfGlue_injective _), Raw.points_empty, Finset.filter_empty,
      Finset.card_empty, pow_zero, one_smul]
  | insert c S hc ih =>
    have hS' := hS.subset (Finset.subset_insert c S)
    rw [Raw.points_insert] at hQ
    obtain ⟨hcQ, hSQ⟩ := Finset.union_subset_iff.mp hQ
    induction c using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := fun e => hS.1 _ (Finset.mem_insert_self _ _) (Sym2.mk_isDiag_iff.mpr e)
      have hx : x ∈ Q := hcQ (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y))
      have hy : y ∈ Q := hcQ (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right x y))
      have hdis : Disjoint s(x, y).toFinset (Raw.points S) := by
        rw [Finset.disjoint_left]
        intro z hz hz'
        obtain ⟨d, hd, hzd⟩ := Raw.mem_points.mp hz'
        exact Finset.disjoint_left.mp (hS.2 _ (Finset.mem_insert_self _ _) d
          (Finset.mem_insert_of_mem hd) fun e => hc (e ▸ hd)) hz (Sym2.mem_toFinset.mpr hzd)
      rw [substProd_insert Q hc hS, glue_mul_of_supportedOn (selfGlue_injective _) ?_
        (supportedOn_place Q _) (supportedOn_substProd Q hS'), glue_turn_place h hx hy hxy,
        ih hS' hSQ, smul_mul_smul_comm, Raw.points_insert, Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdis), pow_add,
        Finset.neg_one_pow_card_filter s(x, y).toFinset]
      · congr 2
        rw [show s(x, y).toFinset = {x, y} from by ext z; simp, Finset.prod_pair hxy]
      · intro u hu v hv e
        exfalso
        exact Finset.disjoint_left.mp hdis (Sym2.mem_toFinset.mpr hu)
          (show u.1 ∈ Raw.points S from (show u = v from e) ▸ hv)

/-- **The value of a glued diagram** is the glued value, up to the sign of the gluing. -/
theorem glue_substRaw (h : IsChordValue a) {p : ι → κ × ℕ} (hp : Function.Injective p)
    (r : ι → Bool) (D : Diagram ι) :
    glue R p r (substRaw a D.chords) = D.glueSign r • substRaw a (D.glue p r).chords := by
  set S := D.chords with hSdef
  set M := 2 * D.degree with hM
  have hS : Raw.IsValid S := D.isValid_chords
  have hMlt : ∀ x ∈ Raw.points S, x.2 < M := fun x hx => snd_lt_two_mul_degree D hx
  have hinj : Set.InjOn (gluePt p r M) (Raw.points S : Set (ι × ℕ)) := fun x hx y hy hxy =>
    gluePt_injOn hp r (hMlt x hx) (hMlt y hy) hxy
  have hq : Function.Injective fun z : ↥(Raw.points S) => gluePt p r M z.1 := fun u v huv =>
    Subtype.ext (hinj u.2 v.2 huv)
  have e2 : substRaw a (D.glue p r).chords =
      glue R (fun z : ↥(Raw.points S) => gluePt p r M z.1) (fun _ => false)
        (substProd a (Raw.points S) S) := by
    show substRaw a (ofRaw (D.chords.image (Sym2.map (gluePt p r M)))).chords = _
    rw [substRaw_ofRaw h (hS.image hinj), substRaw_image_eq_glue h hS hinj]
  rw [e2]
  unfold substRaw
  rw [CompletedChordAlgebra.glue_glue R Subtype.val_injective hp (fun _ => false) r hq
      (t := fun z : ↥(Raw.points S) => r z.1.1) (fun _ => rfl) ?_
      (fun z => (Bool.false_xor _).symm), glue_eq_glue_turn hq,
    glue_turn_substProd h _ r hS Finset.Subset.rfl, map_zsmul]
  · rfl
  · intro u v hs hlt
    rcases (gluePt_lt_iff hp r (hMlt u.1 u.2) (hMlt v.1 v.2) hs).mp hlt with h' | ⟨h', h''⟩
    · exact Or.inl h'
    · exact Or.inr ⟨h', h''⟩

/-- **The substitution commutes with gluing.** -/
theorem glue_subst (h : IsChordValue a) {p : ι → κ × ℕ} (hp : Function.Injective p) (r : ι → Bool)
    (x : CompletedChordAlgebra R ι) : glue R p r (subst h x) = subst h (glue R p r x) := by
  have hlin : ∀ y : ChordAlgebra R ι,
      glue R p r (substLin h y) = substLin h (ChordAlgebra.glue R p r y) := by
    intro y
    have hy : y ∈ Submodule.span R (Set.range (ChordAlgebra.of R ι)) := by
      rw [ChordAlgebra.span_range_of]; exact Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨D, rfl⟩ := hy
      rw [substLin_of, ChordAlgebra.glue_of R hp, map_zsmul, substLin_of, glue_substRaw h hp r D]
    | zero => simp
    | add u v _ _ hu hv => simp only [map_add, hu, hv]
    | smul c u _ hu => simp only [map_smul, hu]
  refine GradedCompletion.ext fun d => ?_
  rw [component_glue, component_subst, component_subst, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [component_glue, ← hlin, component_glue]

end StrandChord
