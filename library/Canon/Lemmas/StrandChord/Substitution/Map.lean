/-
The substitution of an element on two strands for chords, as an algebra map.
-/
import Canon.Lemmas.RingTheory.GradedCompletionSum
import Canon.Lemmas.StrandChord.Completed
import Canon.Lemmas.StrandChord.Substitution.FourTerm

/-!
# The substitution for chords

Let `a` be an element on two strands that can take the place of a chord.  Putting `a` in the place
of every chord is a map of the completed algebras of chord diagrams that respects products
(`StrandChord.subst`).  When the term of degree one of `a` is the chord it is the identity up to
terms of higher degree and so bijective (`StrandChord.subst_bijective`).
-/

noncomputable section

namespace GradedCompletion

open Finset

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℕ → Submodule R A}
  [SetLike.GradedMonoid 𝒜]

/-- The term of lowest possible degree of a product. -/
theorem component_add_mul {m n : ℕ} {x y : GradedCompletion 𝒜} (hx : x ∈ degreeGE 𝒜 m)
    (hy : y ∈ degreeGE 𝒜 n) :
    component 𝒜 (m + n) (x * y) = component 𝒜 m x * component 𝒜 n y := by
  rw [component_mul, sum_eq_single (m, n)]
  · intro p hp hne
    rw [mem_antidiagonal] at hp
    by_cases h1 : p.1 < m
    · rw [mem_degreeGE.mp hx p.1 h1, zero_mul]
    · have h2 : p.2 < n := by
        by_contra h2
        exact hne (Prod.ext (by omega) (by omega))
      rw [mem_degreeGE.mp hy p.2 h2, mul_zero]
  · exact fun h => absurd ((mem_antidiagonal).mpr (rfl : m + n = m + n)) h

/-- A linear map of a completion that is the identity up to terms of higher degree is bijective. -/
theorem bijective_of_sub_mem {T : GradedCompletion 𝒜 →ₗ[R] GradedCompletion 𝒜}
    (hT : ∀ n, ∀ x ∈ degreeGE 𝒜 n, T x - x ∈ degreeGE 𝒜 (n + 1)) : Function.Bijective T := by
  have hT' : ∀ n, ∀ x ∈ degreeGE 𝒜 n, T x ∈ degreeGE 𝒜 n := fun n x hx => by
    have h := Submodule.add_mem _ (degreeGE_antitone 𝒜 n.le_succ (hT n x hx)) hx
    rwa [sub_add_cancel] at h
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    refine eq_of_forall_sub_mem_degreeGE fun n => ?_
    rw [sub_zero]
    induction n with
    | zero => rw [degreeGE_zero]; exact Submodule.mem_top
    | succ n ih =>
      have h := hT n x ih
      rwa [hx, zero_sub, Submodule.neg_mem_iff] at h
  · intro y
    let s : ℕ → GradedCompletion 𝒜 := fun m =>
      ((LinearMap.id - T : Module.End R (GradedCompletion 𝒜)) ^ m) y
    have hstep : ∀ m, s (m + 1) = s m - T (s m) := fun m => by
      simp only [s, pow_succ', Module.End.mul_apply, LinearMap.sub_apply, LinearMap.id_apply]
    have hs : ∀ m, s m ∈ degreeGE 𝒜 m := by
      intro m
      induction m with
      | zero => rw [degreeGE_zero]; exact Submodule.mem_top
      | succ m ih =>
        rw [hstep, ← neg_sub]
        exact Submodule.neg_mem _ (hT m _ ih)
    refine ⟨sumSeq 𝒜 s, GradedCompletion.ext fun d => ?_⟩
    rw [map_sumSeq hT' hs, component_sumSeq]
    have key : ∀ N, ∑ m ∈ range N, component 𝒜 d (T (s m)) =
        component 𝒜 d y - component 𝒜 d (s N) := by
      intro N
      induction N with
      | zero => simp [s]
      | succ N ih =>
        rw [sum_range_succ, ih, hstep, map_sub]
        abel
    rw [key, mem_degreeGE.mp (hs (d + 1)) d d.lt_succ_self, sub_zero]

end GradedCompletion

namespace StrandChord

open CompletedChordAlgebra GradedCompletion

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
  {a : CompletedChordAlgebra R (Fin 2)}

/-- The element `a` put in the place of the chords, as a linear map out of the algebra of chord
diagrams. -/
def substLin (h : IsChordValue a) : ChordAlgebra R ι →ₗ[R] CompletedChordAlgebra R ι :=
  ChordAlgebra.liftLinear R (fun D => substRaw a D.chords) fun _ hT => substRaw_isFourTermQuad h hT

/-- The value of the substitution at the class of a diagram. -/
theorem substLin_of (h : IsChordValue a) (D : Diagram ι) :
    substLin h (ChordAlgebra.of R ι D) = substRaw a D.chords :=
  ChordAlgebra.liftLinear_of R _ _ D

/-- The substitution respects products of classes. -/
theorem substLin_mul (h : IsChordValue a) (x y : ChordAlgebra R ι) :
    substLin h (x * y) = substLin h x * substLin h y := by
  have hx : x ∈ Submodule.span R (Set.range (ChordAlgebra.of R ι)) := by
    rw [ChordAlgebra.span_range_of]; exact Submodule.mem_top
  have hy : y ∈ Submodule.span R (Set.range (ChordAlgebra.of R ι)) := by
    rw [ChordAlgebra.span_range_of]; exact Submodule.mem_top
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨D, rfl⟩ := hx
    obtain ⟨E, rfl⟩ := hy
    have hinj : Set.InjOn (fun z : ι × ℕ => (z.1, z.2 + E.count z.1))
        (Raw.points D.chords : Set (ι × ℕ)) := fun u _ v _ huv => by
      have h1 : u.1 = v.1 := (Prod.mk.inj huv).1
      have h2 : u.2 + E.count u.1 = v.2 + E.count v.1 := (Prod.mk.inj huv).2
      rw [h1] at h2
      exact Prod.ext h1 (by omega)
    rw [← map_mul, substLin_of, substLin_of, substLin_of, Diagram.chords_mul, Finset.union_comm,
      substRaw_union h (D.isValid_chords.image hinj) E.isValid_chords ?_,
      substRaw_image (φ := fun z : ι × ℕ => (z.1, z.2 + E.count z.1)) h D.isValid_chords
        (fun _ _ => rfl) ?_]
    · intro u _ v _ hs hlt
      simp only [hs]
      omega
    · intro u hu v hv hs
      rw [Raw.points_image] at hu
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hu
      have := (E.mem_points_iff v.1 v.2).mp hv
      simp only at hs ⊢
      rw [hs]
      omega
  | zero_left y hy => rw [zero_mul, map_zero, zero_mul]
  | zero_right x hx => rw [mul_zero, map_zero, mul_zero]
  | add_left x y z _ _ _ h1 h2 => rw [add_mul, map_add, h1, h2, map_add, add_mul]
  | add_right x y z _ _ _ h1 h2 => rw [mul_add, map_add, h1, h2, map_add, mul_add]
  | smul_left c x y _ _ h1 => rw [smul_mul_assoc, map_smul, h1, map_smul, smul_mul_assoc]
  | smul_right c x y _ _ h1 => rw [mul_smul_comm, map_smul, h1, map_smul, mul_smul_comm]

/-- The substitution sends the unit to the unit. -/
theorem substLin_one (h : IsChordValue a) : substLin h (1 : ChordAlgebra R ι) = 1 := by
  rw [← map_one (ChordAlgebra.of R ι), substLin_of, Diagram.chords_one, substRaw_empty]

/-- The copy of `a` on a chord has no term of degree `0`. -/
theorem place_mem_degreeGE (h : IsChordValue a) (Q : Finset (ι × ℕ)) (c : Sym2 (ι × ℕ)) :
    place a Q c ∈ degreeGE (ChordAlgebra.degreePart R ↥Q) 1 := by
  rw [mem_degreeGE]
  intro d hd
  obtain rfl : d = 0 := by omega
  unfold place
  rw [component_pull, h.component_zero, map_zero]

/-- The product of the copies on `n` chords has no term of degree below `n`. -/
theorem substProd_mem_degreeGE (h : IsChordValue a) (Q : Finset (ι × ℕ))
    {S : Finset (Sym2 (ι × ℕ))} (hS : Raw.IsValid S) :
    substProd a Q S ∈ degreeGE (ChordAlgebra.degreePart R ↥Q) S.card := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.card_empty, degreeGE_zero]; exact Submodule.mem_top
  | insert c T hc ih =>
    rw [substProd_insert Q hc hS, Finset.card_insert_of_notMem hc, add_comm]
    exact mul_mem_degreeGE (place_mem_degreeGE h Q c) (ih (hS.subset (Finset.subset_insert _ _)))

/-- A raw chord set with `n` chords has a value without terms of degree below `n`. -/
theorem substRaw_mem_degreeGE (h : IsChordValue a) {S : Finset (Sym2 (ι × ℕ))}
    (hS : Raw.IsValid S) : substRaw a S ∈ degreeGE (ChordAlgebra.degreePart R ι) S.card := by
  rw [mem_degreeGE]
  intro d hd
  unfold substRaw
  rw [component_glue, mem_degreeGE.mp (substProd_mem_degreeGE h _ hS) d hd, map_zero]

/-- The substitution does not lower the degree. -/
theorem substLin_mem_degreeGE (h : IsChordValue a) {n : ℕ} {x : ChordAlgebra R ι}
    (hx : x ∈ ChordAlgebra.degreePart R ι n) :
    substLin h x ∈ degreeGE (ChordAlgebra.degreePart R ι) n := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [substLin_of, ← show D.chords.card = n from hD]
    exact substRaw_mem_degreeGE h D.isValid_chords
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | smul c u _ hu => rw [map_smul]; exact Submodule.smul_mem _ c hu

/-- The series whose coefficient of `t ^ n` is the value at the term of degree `n`. -/
def substSeries (h : IsChordValue a) (x : CompletedChordAlgebra R ι) :
    PowerSeries (CompletedChordAlgebra R ι) :=
  PowerSeries.mk fun n => substLin h (component (ChordAlgebra.degreePart R ι) n x)

/-- The substitution of `a` for chords on formal sums. -/
def subst (h : IsChordValue a) : CompletedChordAlgebra R ι →ₐ[R] CompletedChordAlgebra R ι :=
  AlgHom.ofLinearMap
    { toFun := fun x => seriesSum (substSeries h x)
      map_add' := fun x y => GradedCompletion.ext fun d => by
        simp only [map_add, component_seriesSum, substSeries, PowerSeries.coeff_mk,
          Finset.sum_add_distrib]
      map_smul' := fun c x => GradedCompletion.ext fun d => by
        simp only [map_smul, component_seriesSum, substSeries, PowerSeries.coeff_mk,
          Finset.smul_sum, RingHom.id_apply] }
    (by
      show seriesSum (substSeries h 1) = 1
      have e : substSeries h (1 : CompletedChordAlgebra R ι) = 1 := by
        ext n : 1
        rw [substSeries, PowerSeries.coeff_mk, component_one, PowerSeries.coeff_one]
        split_ifs
        · exact substLin_one h
        · exact map_zero _
      rw [e, seriesSum_one])
    (fun x y => by
      show seriesSum (substSeries h (x * y)) =
        seriesSum (substSeries h x) * seriesSum (substSeries h y)
      have hmem : ∀ z : CompletedChordAlgebra R ι,
          substSeries h z ∈ filteredSeries (ChordAlgebra.degreePart R ι) := fun z n => by
        rw [substSeries, PowerSeries.coeff_mk]
        exact substLin_mem_degreeGE h (component_mem n z)
      rw [← seriesSum_mul (hmem x) (hmem y)]
      congr 1
      ext n : 1
      rw [PowerSeries.coeff_mul, substSeries, PowerSeries.coeff_mk, component_mul, map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [substSeries, substSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk, substLin_mul])

/-- The terms of the substitution: only the terms of degree at most `d` contribute to degree
`d`. -/
theorem component_subst (h : IsChordValue a) (x : CompletedChordAlgebra R ι) (d : ℕ) :
    component (ChordAlgebra.degreePart R ι) d (subst h x) = ∑ n ∈ Finset.range (d + 1),
      component (ChordAlgebra.degreePart R ι) d
        (substLin h (component (ChordAlgebra.degreePart R ι) n x)) := by
  show component _ d (seriesSum (substSeries h x)) = _
  simp only [component_seriesSum, substSeries, PowerSeries.coeff_mk]

/-- The substitution on formal sums does not lower the degree. -/
theorem subst_mem_degreeGE (h : IsChordValue a) {n : ℕ} {x : CompletedChordAlgebra R ι}
    (hx : x ∈ degreeGE (ChordAlgebra.degreePart R ι) n) :
    subst h x ∈ degreeGE (ChordAlgebra.degreePart R ι) n := by
  rw [mem_degreeGE] at hx ⊢
  intro d hd
  rw [component_subst]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [hx m (by have := Finset.mem_range.mp hm; omega), map_zero, map_zero]

/-- The substitution at a diagram, as a formal sum. -/
theorem subst_ofDiagram (h : IsChordValue a) (D : Diagram ι) :
    subst h (ofDiagram R D) = substRaw a D.chords := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_subst, ← substLin_of h]
  simp only [component_ofDiagram, apply_ite (substLin h), map_zero, apply_ite
    (component (ChordAlgebra.degreePart R ι) d), Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hd
  · rfl
  · rw [mem_degreeGE.mp (substLin_mem_degreeGE h (ChordAlgebra.of_mem_degreePart R ι D)) d
      (by omega)]

/-- The short strands of `Q` become strands of their own. -/
theorem glue_substProd_component (h : IsChordValue a)
    (h1 : component (ChordAlgebra.degreePart R (Fin 2)) 1 a =
      ChordAlgebra.of R (Fin 2) (Diagram.chord 0 1))
    (Q : Finset (ι × ℕ)) {S : Finset (Sym2 (ι × ℕ))} (hS : Raw.IsValid S)
    (hQ : Raw.points S ⊆ Q) :
    component (ChordAlgebra.degreePart R (ι × ℕ)) S.card
        (glue R (fun z : ↥Q => (z.1, 0)) (fun _ => false) (substProd a Q S)) =
      ChordAlgebra.of R (ι × ℕ) (Diagram.ofRaw (S.image (Sym2.map fun z => (z, 0)))) := by
  have hp : Function.Injective (fun z : ↥Q => (z.1, 0)) := fun u v huv =>
    Subtype.ext (Prod.mk.inj huv).1
  induction S using Finset.induction_on with
  | empty =>
    rw [substProd_empty, glue_one hp, Finset.card_empty, component_zero_one, Finset.image_empty]
    exact (map_one _).symm
  | insert c S hc ih =>
    have hS' := hS.subset (Finset.subset_insert c S)
    rw [Raw.points_insert] at hQ
    obtain ⟨hcQ, hSQ⟩ := Finset.union_subset_iff.mp hQ
    induction c using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := fun e => hS.1 _ (Finset.mem_insert_self _ _) (Sym2.mk_isDiag_iff.mpr e)
      have hx : x ∈ Q := hcQ (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y))
      have hy : y ∈ Q := hcQ (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right x y))
      have hxS : ∀ z ∈ Raw.points S, z ≠ x ∧ z ≠ y := fun z hz => by
        obtain ⟨d, hd, hzd⟩ := Raw.mem_points.mp hz
        have hdis := hS.2 d (Finset.mem_insert_of_mem hd) _ (Finset.mem_insert_self _ _)
          (fun e => hc (e ▸ hd))
        have hnot := Finset.disjoint_left.mp hdis (Sym2.mem_toFinset.mpr hzd)
        exact ⟨fun e => hnot (Sym2.mem_toFinset.mpr (e ▸ Sym2.mem_mk_left x y)),
          fun e => hnot (Sym2.mem_toFinset.mpr (e ▸ Sym2.mem_mk_right x y))⟩
      let e : Fin 2 → ↥Q := ![⟨x, hx⟩, ⟨y, hy⟩]
      have hf : ∀ w i, pairOn x y (w : ↥Q).1 = some i ↔ e i = w := fun w i => by
        rw [pairOn_eq_some_iff hxy]
        fin_cases i <;> simp [e, Subtype.ext_iff]
      have hne' : Function.Injective fun i : Fin 2 => (e i).1 := fun u v huv => by
        fin_cases u <;> fin_cases v <;> simp_all [e, hxy.symm]
      have hpe : Function.Injective fun i : Fin 2 => ((e i).1, 0) := fun u v huv =>
        hne' (Prod.mk.inj huv).1
      have hsep : ∀ u ∈ {z : ↥Q | z.1 = x ∨ z.1 = y},
          ∀ v ∈ {z : ↥Q | z.1 ∈ Raw.points S}, u.1 = v.1 → 0 < 0 ∨ (u = v ∧ false = false) := by
        intro u hu v hv e'
        exfalso
        rcases (hu : u.1 = x ∨ u.1 = y) with hu | hu
        · exact (hxS v.1 hv).1 (e'.symm.trans hu)
        · exact (hxS v.1 hv).2 (e'.symm.trans hu)
      have hlo : glue R (fun z : ↥Q => (z.1, 0)) (fun _ => false) (place a Q s(x, y)) ∈
          degreeGE (ChordAlgebra.degreePart R (ι × ℕ)) 1 := mem_degreeGE.mpr fun d hd => by
        rw [component_glue, mem_degreeGE.mp (place_mem_degreeGE h Q _) d hd, map_zero]
      have hhi : glue R (fun z : ↥Q => (z.1, 0)) (fun _ => false) (substProd a Q S) ∈
          degreeGE (ChordAlgebra.degreePart R (ι × ℕ)) S.card := mem_degreeGE.mpr fun d hd => by
        rw [component_glue, mem_degreeGE.mp (substProd_mem_degreeGE h Q hS') d hd, map_zero]
      rw [substProd_insert Q hc hS, glue_mul_of_supportedOn hp hsep (supportedOn_place_mk h Q x y)
        (supportedOn_substProd Q hS'), Finset.card_insert_of_notMem hc, add_comm,
        component_add_mul hlo hhi, ih hS' hSQ, component_glue, place_mk h, component_pull, h1,
        ChordAlgebra.glue_pull_of_injective hf hp, ChordAlgebra.glue_of R hpe,
        Diagram.glueSign_eq_one (fun _ _ => rfl), one_smul,
        Diagram.glue_of_injective_fst (p := fun i : Fin 2 => ((e i).1, 0)) hne', ← map_mul]
      congr 1
      rw [Diagram.chords_chord (show (0 : Fin 2) ≠ 1 by decide), Finset.image_singleton,
        Sym2.map_mk, Finset.image_insert, Sym2.map_mk, Finset.insert_eq]
      have hv1 : Raw.IsValid ({s((x, 0), (y, 0))} : Finset (Sym2 ((ι × ℕ) × ℕ))) :=
        Raw.isValid_singleton fun e => hxy (Prod.mk.inj e).1
      have hv2 : Raw.IsValid (S.image (Sym2.map fun z : ι × ℕ => (z, 0))) :=
        hS'.image fun u _ v _ huv => (Prod.mk.inj huv).1
      have hdisj : Disjoint (Raw.points ({s((x, 0), (y, 0))} : Finset (Sym2 ((ι × ℕ) × ℕ))))
          (Raw.points (S.image (Sym2.map fun z : ι × ℕ => (z, 0)))) := by
        rw [Raw.points_singleton, Raw.points_image, Finset.disjoint_left]
        intro w hw hw'
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw'
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, and_true] at hw
        rcases hw with e | e
        · exact (hxS z hz).1 e
        · exact (hxS z hz).2 e
      have hne : ∀ u ∈ Raw.points ({s((x, 0), (y, 0))} : Finset (Sym2 ((ι × ℕ) × ℕ))),
          ∀ v ∈ Raw.points (S.image (Sym2.map fun z : ι × ℕ => (z, 0))), u.1 ≠ v.1 := by
        intro u hu v hv e
        rw [Raw.points_singleton] at hu
        rw [Raw.points_image] at hv
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact (hxS z hz).1 e.symm
        · exact (hxS z hz).2 e.symm
      have hid : ∀ U : Finset (Sym2 ((ι × ℕ) × ℕ)), Raw.IsValid U →
          (Diagram.ofRaw U).glue (fun s => (s, 0)) (fun _ => false) = Diagram.ofRaw U := by
        intro U hU
        rw [Diagram.glue_of_injective_fst fun _ _ huv => huv]
        show Diagram.ofRaw ((Diagram.ofRaw U).chords.image (Sym2.map fun z => (z.1, z.2))) = _
        rw [Raw.image_map_eq_self fun _ _ => rfl, Diagram.ofRaw_chords]
      have hu := Diagram.glue_ofRaw_union hv1 hv2 hdisj
        (p := fun s : ι × ℕ => (s, 0)) (fun u v huv => (Prod.mk.inj huv).1) (fun _ => false)
        (fun u hu' v hv' hs => absurd hs (hne u hu' v hv'))
      rw [hid _ (hv1.union hv2 hdisj), hid _ hv1, hid _ hv2] at hu
      rw [hu]
      rfl

/-- **The leading term.**  When the term of degree one of `a` is the chord, the term of degree `n`
of the value of a raw chord set with `n` chords is the class of its diagram. -/
theorem component_substRaw (h : IsChordValue a)
    (h1 : component (ChordAlgebra.degreePart R (Fin 2)) 1 a =
      ChordAlgebra.of R (Fin 2) (Diagram.chord 0 1))
    {S : Finset (Sym2 (ι × ℕ))} (hS : Raw.IsValid S) :
    component (ChordAlgebra.degreePart R ι) S.card (substRaw a S) =
      ChordAlgebra.of R ι (Diagram.ofRaw S) := by
  have hp : Function.Injective (fun z : ↥(Raw.points S) => (z.1, 0)) := fun u v huv =>
    Subtype.ext (Prod.mk.inj huv).1
  have hg : glue R (fun z : ι × ℕ => z) (fun _ => false)
      (glue R (fun z : ↥(Raw.points S) => (z.1, 0)) (fun _ => false)
        (substProd a (Raw.points S) S)) = substRaw a S :=
    CompletedChordAlgebra.glue_glue R hp Function.injective_id _ _ Subtype.val_injective
      (fun _ => rfl) (fun _ _ _ hlt => Or.inl hlt) (fun _ => rfl) _
  have hinj : Set.InjOn (fun z : ι × ℕ => (z, 0)) (Raw.points S : Set (ι × ℕ)) :=
    fun u _ v _ huv => (Prod.mk.inj huv).1
  have hv := hS.image hinj
  rw [← hg, component_glue, glue_substProd_component h h1 _ hS Finset.Subset.rfl,
    ChordAlgebra.glue_of R (fun _ _ huv => huv), Diagram.glueSign_eq_one (fun _ _ => rfl),
    one_smul, Diagram.glue_ofRaw hv (fun _ _ huv => huv) _ (φ := Prod.fst) (fun _ _ => rfl)
      (fun _ _ _ _ _ hlt => hlt) ?_, Raw.image_image_map]
  · rw [Raw.image_map_eq_self (φ := Prod.fst ∘ fun z : ι × ℕ => (z, 0)) fun _ _ => rfl]
  · intro u hu v hv' huv hlt
    rw [Raw.points_image] at hu hv'
    obtain ⟨u', -, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v', -, rfl⟩ := Finset.mem_image.mp hv'
    exact absurd hlt (lt_irrefl 0)

/-- The substitution of `a` is the identity up to terms of higher degree. -/
theorem subst_sub_mem_degreeGE (h : IsChordValue a)
    (h1 : component (ChordAlgebra.degreePart R (Fin 2)) 1 a =
      ChordAlgebra.of R (Fin 2) (Diagram.chord 0 1))
    {n : ℕ} {x : CompletedChordAlgebra R ι} (hx : x ∈ degreeGE (ChordAlgebra.degreePart R ι) n) :
    subst h x - x ∈ degreeGE (ChordAlgebra.degreePart R ι) (n + 1) := by
  have lead : ∀ m, ∀ y ∈ ChordAlgebra.degreePart R ι m,
      component (ChordAlgebra.degreePart R ι) m (substLin h y) = y := by
    intro m y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨D, hD, rfl⟩ := hy
      rw [substLin_of, ← show D.chords.card = m from hD, component_substRaw h h1 D.isValid_chords,
        Diagram.ofRaw_chords]
    | zero => rw [map_zero, map_zero]
    | add u v _ _ hu hv => rw [map_add, map_add, hu, hv]
    | smul c u _ hu => rw [map_smul, map_smul, hu]
  refine mem_degreeGE.mpr fun d hd => ?_
  rw [map_sub, component_subst, Finset.sum_eq_single d]
  · rw [lead d _ (component_mem d x), sub_self]
  · intro m hm hmd
    rw [mem_degreeGE.mp hx m (by have := Finset.mem_range.mp hm; omega), map_zero, map_zero]
  · exact fun hd' => absurd (Finset.self_mem_range_succ d) hd'

/-- **The substitution is bijective** when the term of degree one of `a` is the chord. -/
theorem subst_bijective (h : IsChordValue a)
    (h1 : component (ChordAlgebra.degreePart R (Fin 2)) 1 a =
      ChordAlgebra.of R (Fin 2) (Diagram.chord 0 1)) :
    Function.Bijective (subst (ι := ι) h) :=
  GradedCompletion.bijective_of_sub_mem (T := (subst h).toLinearMap)
    fun _ _ hx => subst_sub_mem_degreeGE h h1 hx

end StrandChord
