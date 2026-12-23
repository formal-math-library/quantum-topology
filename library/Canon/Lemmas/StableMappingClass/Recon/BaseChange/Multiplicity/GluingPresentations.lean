/-
Presentations of the gluing maps and of two gluings in succession.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Maps.GluingLaws
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.GluingPoint
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.Nodes
import Canon.Lemmas.StableMappingClass.Recon.Detection.GluingCompose

/-!
# Presentations of gluing maps

A map of a product of spaces of curves which is gluing along a pattern has a presentation, and so
has one which glues in two stages, its joins being those of both stages.  The gluing maps of
Deligne–Mumford data, non-separating or with chosen labels, are gluings along their patterns.

## Main definitions

* `StableMappingClass.Recon.ClassProduct`: points stand for families of classes of curves.
* `GluingPresentation.ofPattern`, `GluingPresentation.comp`: the presentations.

## Main results

* `ClassProduct.single`, `ClassProduct.prod`: one space and products.
* `ncard_compJoins`: the joins of two stages.
* `IsGluingHomeomorph.glueNonsep_eq_glueMap`, `IsGluingHomeomorph.labelGlue_eq_glueMap`.
-/

open Set Function Topology
open scoped Manifold
open StableMappingClass.Moduli

universe u

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ} {ι : Type} [Fintype ι] {gs ns : ι → ℕ}
  {joins : Set (Sym2 (Σ v, Fin (ns v)))} {leg : Fin n → Σ v, Fin (ns v)}

/-- A pattern with the labels permuted. -/
theorem IsGluingPattern.permLeg (h : IsGluingPattern gs ns g n joins leg)
    (σ : Equiv.Perm (Fin n)) :
    IsGluingPattern gs ns g n joins fun j => leg (σ.symm j) :=
  { h with
    injective_leg := h.injective_leg.comp σ.symm.injective
    leg_notMem := fun j => h.leg_notMem (σ.symm j)
    covers := fun p => (h.covers p).imp_left fun ⟨j, hj⟩ => ⟨σ j, by simp [hj]⟩ }

/-- Relabelling a glued curve glues with the labels permuted. -/
theorem relabelMap_glueMap (h : IsGluingPattern gs ns g n joins leg) (σ : Equiv.Perm (Fin n))
    (w : ∀ v, StableNodalCurve.Moduli (gs v) (ns v)) :
    relabelMap g σ (glueMap h w) = glueMap (h.permLeg σ) w := by
  choose Cs hCs using fun v => exists_mk_eq (w v)
  obtain rfl : (fun v => StableNodalCurve.Moduli.mk (Cs v)) = w := funext hCs
  obtain ⟨C, hC⟩ := exists_isGluing h Cs
  obtain ⟨D, hD⟩ := exists_isGluing (isGluingPattern_relabel g σ) fun _ => C
  rw [glueMap_eq h hC, relabelMap_eq hD]
  obtain ⟨hcov, i, hi, hb, hn, hm⟩ := hC
  obtain ⟨-, j, hj, hbj, hnj, hmj⟩ := hD
  refine (glueMap_eq (h.permLeg σ) ⟨(h.permLeg σ).covers, fun v => j () ∘ i v,
    fun v => ⟨(hj ()).1.comp (hi v).1, (hj ()).2.comp (hi v).2⟩, ?_, ?_, fun a => ?_⟩).symm
  · exact (show Bijective (j ()) from ⟨fun x y hxy => eq_of_heq (Sigma.mk.inj_iff.1
      (hbj.1 (a₁ := ⟨(), x⟩) (a₂ := ⟨(), y⟩) hxy)).2,
      fun y => ⟨(hbj.2 y).choose.2, (hbj.2 y).choose_spec⟩⟩).comp hb
  · rw [hnj, image_empty, union_empty]
    refine (iUnion_const (ι := Unit) (Sym2.map (j ()) '' C.nodePairs)).trans ?_
    rw [hn, image_union, image_iUnion]
    simp only [← image_comp, comp_def, Sym2.map_map]
  · exact (hmj a).trans (congrArg (j ()) (hm _))

/-- Gluing one curve along nothing, the labels kept, changes nothing. -/
theorem glueMap_relabel_one (w : Unit → StableNodalCurve.Moduli g n) :
    glueMap (isGluingPattern_relabel g (1 : Equiv.Perm (Fin n))) w = w () :=
  relabelMap_one (w ())

end StableMappingClass.Moduli

namespace StableMappingClass.Recon

variable {g n : ℕ}

/-- **Points standing for families of classes of curves**, every family, products of charts with
families being charts. -/
structure ClassProduct {X : Type u} [TopologicalSpace X] {e : ℕ} (wX : X → ℕ)
    (chartX : X → OrbifoldChart e X) {ι : Type} [Fintype ι] (gs ns : ι → ℕ)
    (point : (∀ v, StableNodalCurve.Moduli (gs v) (ns v)) → X) : Prop where
  /-- Every point stands for a family. -/
  surjective : Surjective point
  /-- The product of charts with families is a chart. -/
  exists_chart : ∀ c' : ∀ v, OrbifoldChart (3 * gs v + ns v - 3)
      (StableNodalCurve.Moduli (gs v) (ns v)), (∀ v, IsFamilyChart (c' v)) →
    ∃ (cX : OrbifoldChart e X)
      (lX : (∀ v, Fin (3 * gs v + ns v - 3) → ℂ) ≃L[ℂ] (Fin e → ℂ)),
      cX.IsChartOf wX chartX ∧ ∀ w, (∀ v, w v ∈ (c' v).source) →
        lX w ∈ cX.source ∧ cX.toFun (lX w) = point fun v => (c' v).toFun (w v)
  /-- The weight is the product of the orders of the automorphism groups. -/
  weight_point : ∀ Cs : ∀ v, StableNodalCurve (gs v) (ns v),
    wX (point fun v => StableNodalCurve.Moduli.mk (Cs v)) =
      ∏ v, Nat.card (automorphisms (Cs v))

/-- A space of curves. -/
theorem ClassProduct.single {gs ns : Unit → ℕ} {X : Type u} [TopologicalSpace X]
    (eX : X ≃ₜ StableNodalCurve.Moduli (gs ()) (ns ())) {wX : X → ℕ}
    {chartX : X → OrbifoldChart (3 * gs () + ns () - 3) X}
    (hX : ∀ c, IsFamilyChart c → (c.mapHomeomorph eX.symm).IsChartOf wX chartX) :
    ClassProduct wX chartX gs ns fun w => eX.symm (w ()) := by
  refine ⟨fun x => ⟨fun _ => eX x, eX.symm_apply_apply x⟩, fun c' hc' => ?_, fun Cs => ?_⟩
  let l : (∀ v, Fin (3 * gs v + ns v - 3) → ℂ) ≃ₗ[ℂ] (Fin (3 * gs () + ns () - 3) → ℂ) :=
    { toFun := fun w => w ()
      invFun := fun z _ => z
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  · exact ⟨(c' ()).mapHomeomorph eX.symm, l.toContinuousLinearEquiv, hX _ (hc' ()),
      fun w hw => ⟨hw (), rfl⟩⟩
  · have hs : 2 < 2 * gs () + ns () := by
      by_contra hlt
      exact (isEmpty_moduli_of_le_two (not_lt.1 hlt)).false (StableNodalCurve.Moduli.mk (Cs ()))
    obtain ⟨c, h0, hcard, hfam, hlift, -⟩ := exists_orbifoldChart hs (Cs ())
    have hw := (hX c ⟨hcard, hfam, hlift⟩).weight_eq 0 c.zero_mem
    rw [show (c.mapHomeomorph eX.symm).toFun 0 = eX.symm (StableNodalCurve.Moduli.mk (Cs ())) from
      congrArg eX.symm h0] at hw
    simp only [Finset.univ_unique, Finset.prod_singleton]
    exact hw.trans (hcard 0 c.zero_mem _ h0.symm).symm

/-- A family is given on the groups of its indices. -/
private theorem exists_forall_apply_eq {ι : Type} {κ : Bool → Type} (β : (Σ b, κ b) ≃ ι)
    (T : ι → Type*) (x : ∀ b (u : κ b), T (β ⟨b, u⟩)) :
    ∃ w : ∀ v, T v, ∀ b u, w (β ⟨b, u⟩) = x b u :=
  ⟨Equiv.piCongrLeft T β fun q => x q.1 q.2,
    fun b u => Equiv.piCongrLeft_apply_apply (P := T) β (fun q => x q.1 q.2) ⟨b, u⟩⟩

/-- A product of two such spaces. -/
theorem ClassProduct.prod {X₁ X₂ : Type u} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {e₁ e₂ : ℕ} {w₁ : X₁ → ℕ} {ch₁ : X₁ → OrbifoldChart e₁ X₁} {w₂ : X₂ → ℕ}
    {ch₂ : X₂ → OrbifoldChart e₂ X₂} {ι : Type} [Fintype ι] {gs ns : ι → ℕ} {κ : Bool → Type}
    [∀ b, Fintype (κ b)] (β : (Σ b, κ b) ≃ ι)
    {p₁ : (∀ u, StableNodalCurve.Moduli (gs (β ⟨false, u⟩)) (ns (β ⟨false, u⟩))) → X₁}
    {p₂ : (∀ u, StableNodalCurve.Moduli (gs (β ⟨true, u⟩)) (ns (β ⟨true, u⟩))) → X₂}
    (h₁ : ClassProduct w₁ ch₁ (fun u => gs (β ⟨false, u⟩)) (fun u => ns (β ⟨false, u⟩)) p₁)
    (h₂ : ClassProduct w₂ ch₂ (fun u => gs (β ⟨true, u⟩)) (fun u => ns (β ⟨true, u⟩)) p₂) :
    ClassProduct (fun z : X₁ × X₂ => w₁ z.1 * w₂ z.2) (fun z => (ch₁ z.1).prod (ch₂ z.2))
      gs ns fun w => (p₁ fun u => w (β ⟨false, u⟩), p₂ fun u => w (β ⟨true, u⟩)) := by
  refine ⟨fun z => ?_, fun c' hc' => ?_, fun Cs => ?_⟩
  · obtain ⟨a, ha⟩ := h₁.surjective z.1
    obtain ⟨b, hb⟩ := h₂.surjective z.2
    obtain ⟨w, hw⟩ := exists_forall_apply_eq β (fun v => StableNodalCurve.Moduli (gs v) (ns v))
      fun c => match c with
        | false => a
        | true => b
    refine ⟨w, Prod.ext ?_ ?_⟩ <;> simp only [hw]
    exacts [ha, hb]
  rotate_left
  · rw [← β.prod_comp, Fintype.prod_sigma, Fintype.prod_bool]
    exact (congrArg₂ (· * ·) (h₁.weight_point fun u => Cs (β ⟨false, u⟩))
      (h₂.weight_point fun u => Cs (β ⟨true, u⟩))).trans (mul_comm _ _)
  obtain ⟨c₁, l₁, hc₁, h₁'⟩ := h₁.exists_chart (fun u => c' (β ⟨false, u⟩)) fun u => hc' _
  obtain ⟨c₂, l₂, hc₂, h₂'⟩ := h₂.exists_chart (fun u => c' (β ⟨true, u⟩)) fun u => hc' _
  let L : (∀ v, Fin (3 * gs v + ns v - 3) → ℂ) →ₗ[ℂ] (Fin e₁ → ℂ) × (Fin e₂ → ℂ) :=
    { toFun := fun w => (l₁ fun u => w (β ⟨false, u⟩), l₂ fun u => w (β ⟨true, u⟩))
      map_add' := fun v w => Prod.ext (map_add l₁ _ _) (map_add l₂ _ _)
      map_smul' := fun t w => Prod.ext (map_smul l₁ t _) (map_smul l₂ t _) }
  have hL : Bijective L := by
    refine ⟨fun v w h => funext fun x => ?_, fun z => ?_⟩
    · obtain ⟨⟨b, u⟩, rfl⟩ := β.surjective x
      cases b
      exacts [congrFun (l₁.injective (congrArg Prod.fst h)) u,
        congrFun (l₂.injective (congrArg Prod.snd h)) u]
    · obtain ⟨w, hw⟩ := exists_forall_apply_eq β (fun v => Fin (3 * gs v + ns v - 3) → ℂ)
        fun c => match c with
          | false => l₁.symm z.1
          | true => l₂.symm z.2
      refine ⟨w, Prod.ext ?_ ?_⟩
      · change l₁ (fun u => w (β ⟨false, u⟩)) = z.1
        simp only [hw, ContinuousLinearEquiv.apply_symm_apply]
      · change l₂ (fun u => w (β ⟨true, u⟩)) = z.2
        simp only [hw, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨c₁.prod c₂,
    (LinearEquiv.ofBijective L hL).toContinuousLinearEquiv.trans (splitCoord e₁ e₂).symm,
    hc₁.prod hc₂, fun w hw => ?_⟩
  obtain ⟨s₁, t₁⟩ := h₁' (fun u => w (β ⟨false, u⟩)) fun u => hw _
  obtain ⟨s₂, t₂⟩ := h₂' (fun u => w (β ⟨true, u⟩)) fun u => hw _
  simp [OrbifoldChart.prod, L, s₁, s₂, t₁, t₂]

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {e : ℕ}
  {eY : Y ≃ₜ StableNodalCurve.Moduli g n} {wX : X → ℕ} {chartX : X → OrbifoldChart e X}
  {f : C(X, Y)} {ι : Type} [Fintype ι] {gs ns : ι → ℕ}
  {point : (∀ v, StableNodalCurve.Moduli (gs v) (ns v)) → X}

/-- **A map which glues along a pattern is presented by it.** -/
def GluingPresentation.ofPattern {joins : Set (Sym2 (Σ v, Fin (ns v)))}
    {leg : Fin n → Σ v, Fin (ns v)} (h : IsGluingPattern gs ns g n joins leg)
    (hX : ClassProduct wX chartX gs ns point) (hf : ∀ w, eY (f (point w)) = glueMap h w) :
    GluingPresentation eY wX chartX f where
  ι := ι
  gs := gs
  ns := ns
  joins := joins
  leg := leg
  point := point
  apply_eq C Cs hC := (hf _).trans (glueMap_eq h hC)
  exists_eq x := by
    obtain ⟨w, rfl⟩ := hX.surjective x
    choose Cs hCs using fun v => exists_mk_eq (w v)
    obtain ⟨C, hC⟩ := exists_isGluing h Cs
    exact ⟨C, Cs, hC, congrArg point (funext hCs)⟩
  exists_chart := hX.exists_chart
  weight_point := hX.weight_point

variable {κ : Type} [Fintype κ] {μ : κ → Type} [∀ k, Fintype (μ k)] {ls ms : κ → ℕ}
  (β : (Σ k, μ k) ≃ ι) {J' : Set (Sym2 (Σ k, Fin (ms k)))} {L' : Fin n → Σ k, Fin (ms k)}
  {J : ∀ k, Set (Sym2 (Σ i : μ k, Fin (ns (β ⟨k, i⟩))))}
  {L : ∀ k, Fin (ms k) → Σ i : μ k, Fin (ns (β ⟨k, i⟩))}

/-- The joins of two stages of gluing. -/
def compJoins (ns : ι → ℕ) (J' : Set (Sym2 (Σ k, Fin (ms k))))
    (J : ∀ k, Set (Sym2 (Σ i : μ k, Fin (ns (β ⟨k, i⟩)))))
    (L : ∀ k, Fin (ms k) → Σ i : μ k, Fin (ns (β ⟨k, i⟩))) : Set (Sym2 (Σ v, Fin (ns v))) :=
  (⋃ k, Sym2.map (liftLabel ns β k) '' J k) ∪ Sym2.map (stageLabel β L) '' J'

/-- **A map which glues in two stages is presented by both.** -/
def GluingPresentation.comp (h' : IsGluingPattern ls ms g n J' L')
    (h : ∀ k, IsGluingPattern (fun i => gs (β ⟨k, i⟩)) (fun i => ns (β ⟨k, i⟩)) (ls k) (ms k)
      (J k) (L k))
    (hX : ClassProduct wX chartX gs ns point)
    (hf : ∀ w, eY (f (point w)) = glueMap h' fun k => glueMap (h k) fun i => w (β ⟨k, i⟩)) :
    GluingPresentation eY wX chartX f where
  ι := ι
  gs := gs
  ns := ns
  joins := compJoins β ns J' J L
  leg := stageLabel β L ∘ L'
  point := point
  apply_eq C Cs hC := by
    choose Ds hDs using fun k => exists_isGluing (h k) fun i => Cs (β ⟨k, i⟩)
    obtain ⟨C', hC'⟩ := exists_isGluing h' Ds
    rw [hf, ← mk_eq_of_isGluing (isGluing_comp β hC' hDs) hC fun _ => rfl, ← glueMap_eq h' hC']
    exact congrArg (glueMap h') (funext fun k => glueMap_eq (h k) (hDs k))
  exists_eq x := by
    obtain ⟨w, rfl⟩ := hX.surjective x
    choose Cs hCs using fun v => exists_mk_eq (w v)
    choose Ds hDs using fun k => exists_isGluing (h k) fun i => Cs (β ⟨k, i⟩)
    obtain ⟨C', hC'⟩ := exists_isGluing h' Ds
    exact ⟨C', Cs, isGluing_comp β hC' hDs, congrArg point (funext hCs)⟩
  exists_chart := hX.exists_chart
  weight_point := hX.weight_point

omit [Fintype κ] [∀ k, Fintype (μ k)] [Fintype ι] in
/-- Labels of different groups differ. -/
private theorem liftLabel_inj {k l : κ} {p : Σ i : μ k, Fin (ns (β ⟨k, i⟩))}
    {q : Σ i : μ l, Fin (ns (β ⟨l, i⟩))}
    (h : liftLabel ns β k p = liftLabel ns β l q) :
    (⟨k, p⟩ : Σ k, Σ i : μ k, Fin (ns (β ⟨k, i⟩))) = ⟨l, q⟩ := by
  obtain ⟨i, a⟩ := p
  obtain ⟨j, b⟩ := q
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 h
  obtain ⟨rfl, h₃⟩ := Sigma.mk.inj_iff.1 (β.injective h₁)
  obtain rfl := eq_of_heq h₃
  obtain rfl : a = b := eq_of_heq h₂
  rfl

omit [Fintype ι] in
/-- **The joins of both stages count.** -/
theorem ncard_compJoins (h : ∀ k, IsGluingPattern (fun i => gs (β ⟨k, i⟩))
    (fun i => ns (β ⟨k, i⟩)) (ls k) (ms k) (J k) (L k)) :
    (compJoins β ns J' J L).ncard = (∑ k, (J k).ncard) + J'.ncard := by
  have hlift : ∀ k, Injective (liftLabel ns β k) := fun k p q hpq =>
    eq_of_heq (Sigma.mk.inj_iff.1 (liftLabel_inj β hpq)).2
  have hstage : Injective (stageLabel β L) := by
    rintro ⟨k, a⟩ ⟨l, b⟩ hab
    obtain ⟨rfl, hab⟩ := Sigma.mk.inj_iff.1 (liftLabel_inj β hab)
    obtain rfl : a = b := (h k).injective_leg (eq_of_heq hab)
    rfl
  rw [compJoins, ncard_union_eq, ncard_iUnion_of_finite (fun k => (toFinite _).image _),
    finsum_eq_sum_of_fintype, ncard_image_of_injective _ (Sym2.map.injective hstage)]
  · simp only [ncard_image_of_injective _ (Sym2.map.injective (hlift _))]
  · intro k l hkl
    refine disjoint_left.2 ?_
    rintro _ ⟨y, -, rfl⟩ ⟨z, -, hz⟩
    induction z using Sym2.ind with
    | h a b =>
      obtain ⟨p, -, hp⟩ := Sym2.mem_map.1 (hz ▸ Sym2.mem_map.2 ⟨a, Sym2.mem_mk_left a b, rfl⟩ :
        liftLabel ns β l a ∈ Sym2.map (liftLabel ns β k) y)
      exact hkl (congrArg Sigma.fst (liftLabel_inj β hp))
  · refine disjoint_left.2 ?_
    rintro _ hmem ⟨z, -, rfl⟩
    obtain ⟨k, y, hy, hyz⟩ := mem_iUnion.1 hmem
    induction z using Sym2.ind with
    | h a b =>
      obtain ⟨p, hp, hpa⟩ := Sym2.mem_map.1 (hyz ▸
        Sym2.mem_map.2 ⟨a, Sym2.mem_mk_left a b, rfl⟩ :
          stageLabel β L a ∈ Sym2.map (liftLabel ns β k) y)
      obtain ⟨l, c⟩ := a
      obtain ⟨rfl, hp'⟩ := Sigma.mk.inj_iff.1 (liftLabel_inj β hpa)
      exact (h k).leg_notMem c y hy (eq_of_heq hp' ▸ hp)

omit [Fintype κ] [∀ k, Fintype (μ k)] in
/-- **Two stages, the second of two curves**: the presentation by patterns for each of them. -/
theorem exists_gluingPresentation_comp_bool {μ : Bool → Type} [∀ b, Fintype (μ b)]
    (β : (Σ k, μ k) ≃ ι) {ls ms : Bool → ℕ} {J' : Set (Sym2 (Σ k, Fin (ms k)))}
    {L' : Fin n → Σ k, Fin (ms k)} (h' : IsGluingPattern ls ms g n J' L')
    {J₁ : Set (Sym2 (Σ i : μ false, Fin (ns (β ⟨false, i⟩))))}
    {L₁ : Fin (ms false) → Σ i : μ false, Fin (ns (β ⟨false, i⟩))}
    (h₁ : IsGluingPattern (fun i => gs (β ⟨false, i⟩)) (fun i => ns (β ⟨false, i⟩)) (ls false)
      (ms false) J₁ L₁)
    {J₂ : Set (Sym2 (Σ i : μ true, Fin (ns (β ⟨true, i⟩))))}
    {L₂ : Fin (ms true) → Σ i : μ true, Fin (ns (β ⟨true, i⟩))}
    (h₂ : IsGluingPattern (fun i => gs (β ⟨true, i⟩)) (fun i => ns (β ⟨true, i⟩)) (ls true)
      (ms true) J₂ L₂)
    (hX : ClassProduct wX chartX gs ns point)
    (hf : ∀ w, eY (f (point w)) = glueMap h' (Bool.rec
      (motive := fun k => StableNodalCurve.Moduli (ls k) (ms k))
      (glueMap h₁ fun i => w (β ⟨false, i⟩)) (glueMap h₂ fun i => w (β ⟨true, i⟩)))) :
    ∃ Q : GluingPresentation eY wX chartX f,
      Q.joins.ncard = J₁.ncard + J₂.ncard + J'.ncard := by
  let J : ∀ k, Set (Sym2 (Σ i : μ k, Fin (ns (β ⟨k, i⟩)))) := fun k =>
    Bool.rec (motive := fun k => Set (Sym2 (Σ i : μ k, Fin (ns (β ⟨k, i⟩))))) J₁ J₂ k
  let L : ∀ k, Fin (ms k) → Σ i : μ k, Fin (ns (β ⟨k, i⟩)) := fun k =>
    Bool.rec (motive := fun k => Fin (ms k) → Σ i : μ k, Fin (ns (β ⟨k, i⟩))) L₁ L₂ k
  have h : ∀ k, IsGluingPattern (fun i => gs (β ⟨k, i⟩)) (fun i => ns (β ⟨k, i⟩)) (ls k) (ms k)
      (J k) (L k) := fun k => by cases k <;> assumption
  refine ⟨.comp β h' h hX fun w => (hf w).trans
    (congrArg (glueMap h') (funext fun k => by cases k <;> rfl)), ?_⟩
  refine (ncard_compJoins β h).trans ?_
  rw [Fintype.sum_bool, add_comm (J true).ncard]

section Maps

variable {M : ModuliIntersectionData.{1}} {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n}
  (he : IsGluingHomeomorph M e) {g' g₁ n₁ g₂ n₂ : ℕ}
include he

/-- **Non-separating gluing** of the data glues along its pattern. -/
theorem IsGluingHomeomorph.glueNonsep_eq_glueMap (h : g' + 1 = g)
    (w : Unit → StableNodalCurve.Moduli g' (n + 2)) :
    e g n (M.glueNonsep h ((e g' (n + 2)).symm (w ()))) =
      glueMap (isGluingPattern_nonsep h) w := by
  obtain ⟨C₀, hC₀⟩ := exists_mk_eq (w ())
  obtain rfl : (fun _ => StableNodalCurve.Moduli.mk C₀) = w := funext fun _ => hC₀
  obtain ⟨D, hD⟩ := exists_isGluing (isGluingPattern_nonsep h) fun _ => C₀
  rw [he.glueNonsep g g' n h C₀ D hD, glueMap_eq (isGluingPattern_nonsep h) hD]

/-- **Separating gluing** glues along its pattern. -/
theorem IsGluingHomeomorph.glueSep_eq_glueMap (hg : g₁ + g₂ = g) (hn : n₁ + n₂ = n)
    (w : ∀ b, StableNodalCurve.Moduli (cond b g₂ g₁) (cond b n₂ n₁ + 1)) :
    e g n (M.glueSep hg hn ((e g₁ (n₁ + 1)).symm (w false), (e g₂ (n₂ + 1)).symm (w true))) =
      glueMap (isGluingPattern_sep (fun b => cond b g₂ g₁) (fun b => cond b n₂ n₁) hg hn) w := by
  rw [glueSep_eq_glueSepMap he.glueSep, Homeomorph.apply_symm_apply,
    Homeomorph.apply_symm_apply]
  refine congrArg (glueMap (isGluingPattern_sep (fun b => cond b g₂ g₁) (fun b => cond b n₂ n₁)
    hg hn)) (funext fun b => ?_)
  cases b <;> rfl

/-- **Gluing with chosen labels** glues along the permuted pattern of separating gluing. -/
theorem IsGluingHomeomorph.labelGlue_eq_glueMap (hg : g₁ + g₂ = g)
    (l : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    (w : ∀ b, StableNodalCurve.Moduli (cond b g₂ g₁) (cond b n₂ n₁ + 1)) :
    e g n (labelGlue M hg l
        ((e g₁ (n₁ + 1)).symm (w false), (e g₂ (n₂ + 1)).symm (w true))) =
      glueMap ((isGluingPattern_sep (fun b => cond b g₂ g₁) (fun b => cond b n₂ n₁) hg
        (card_labels l)).permLeg (labelPerm l)) w := by
  change e g n (M.relabel (labelPerm l) (M.glueSep hg (card_labels l) _)) = _
  rw [relabel_eq_relabelMap he.relabel, he.glueSep_eq_glueMap hg (card_labels l),
    relabelMap_glueMap]

end Maps

end StableMappingClass.Recon
