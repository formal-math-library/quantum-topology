import Canon.Lemmas.LanglandsTheory.SegalLocal.LabelDiscs
import Canon.Lemmas.LanglandsTheory.Tori.ModelSections.DiscPuncture
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.DiscUnits

/-!
# Ratios of coordinates less their values on discs

Let points of a curve with labels lie in two affine opens, each with a coordinate that separates
them.  Then the two coordinates less their values at one of the points differ by a unit on the disc
around all points, as both generate the ideal of its graph there, and so on the discs of all nodes.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main results

* `SatakeTheory.curveValue_sub_mem_span`: functions less their values are multiples of a coordinate
  less its value.
* `SatakeTheory.coordinateFunctions_mem_nonZeroDivisors`: a coordinate less its value at a point of
  the disc is no zero divisor.
* `SatakeTheory.exists_discUnits_eq_mul`: two coordinates less their values differ by units.
-/

noncomputable section

universe u w

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands LanglandsStatement
  FactorisationOperation
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

namespace SatakeTheory

/-- Functions that vanish on a section are multiples, on a disc, of a function that generates the
ideal of the section modulo its square, when other sections at which this function vanishes meet the
section. -/
theorem map_mem_span_of_separated {R B S P : Type*} [CommRing R] [CommRing B] [CommRing S]
    {v : P → B →+* R} {w : B →+* R} {σ : B →+* S} {e : B}
    (hv : ∀ p, Function.Surjective (v p)) (hfg : (RingHom.ker w).FG)
    (hsq : RingHom.ker w ≤ Ideal.span {e} ⊔ RingHom.ker w ^ 2)
    (hmax : ∀ m : Ideal S, m.IsMaximal → ∃ p, RingHom.ker (v p) ≤ m.comap σ)
    (hsep : ∀ p (m : Ideal R), m.IsPrime → v p e ∈ m → ∀ b, v p b - w b ∈ m) {b : B}
    (hb : b ∈ RingHom.ker w) : σ b ∈ Ideal.span {σ e} := by
  -- near the section the function generates its ideal
  obtain ⟨r, hr, hrw⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup hfg le_rfl
    (by rwa [smul_eq_mul, ← pow_two])
  have hr1 : w r = 1 := by rwa [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hr
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hrw (Submodule.smul_mem_pointwise_smul b r _ hb))
  -- away from the section it has no zeros
  have htop : Ideal.span {σ e, σ r} = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    rw [Ideal.span_le] at hle
    obtain ⟨p, hp⟩ := hmax m hm
    have hmem : ∀ b, σ b ∈ m → v p b ∈ (m.comap σ).map (v p) := fun b hb =>
      Ideal.mem_map_of_mem _ hb
    have hprime : ((m.comap σ).map (v p)).IsPrime :=
      Ideal.map_isPrime_of_surjective (hv p) hp
    refine hprime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    have := sub_mem (hmem r (hle (by simp))) (hsep p _ hprime (hmem e (hle (by simp))) r)
    rwa [sub_sub_cancel, hr1] at this
  obtain ⟨a, d, had⟩ := Ideal.mem_span_pair.1 (htop.ge (Submodule.mem_top (x := (1 : S))))
  have hc' : σ c * σ e = σ r * σ b := by rw [← map_mul, ← map_mul, hc, smul_eq_mul]
  exact Ideal.mem_span_singleton'.2 ⟨a * σ b + d * σ c, by linear_combination σ b * had + d * hc'⟩

section Values

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {R : CommAlgCat.{u} k}
  {q q' : testScheme R ⟶ X} {V W : X.left.Opens}

/-- Points that agree modulo an ideal for the functions on an affine open do so for all functions
near them. -/
theorem curveValue_sub_mem_of_forall (hVa : IsAffineOpen V) (hq : ⊤ ≤ q.left ⁻¹ᵁ V)
    (hq' : ⊤ ≤ q'.left ⁻¹ᵁ V) {m : Ideal R}
    (h : ∀ a, curveValue q hq a - curveValue q' hq' a ∈ m) (hW : ⊤ ≤ q.left ⁻¹ᵁ W)
    (hW' : ⊤ ≤ q'.left ⁻¹ᵁ W) (a : Γ(X.left, W)) : curveValue q hW a - curveValue q' hW' a ∈ m := by
  let φ : R ⟶ CommAlgCat.of k (R ⧸ m) := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k m)
  have e : testHom φ ≫ q = testHom φ ≫ q' := by
    refine Over.OverMorphism.ext ?_
    have h₁ : CommRingCat.ofHom (curveValue q hq) ≫ CommRingCat.ofHom φ.hom.toRingHom =
        CommRingCat.ofHom (curveValue q' hq') ≫ CommRingCat.ofHom φ.hom.toRingHom :=
      CommRingCat.hom_ext (RingHom.ext fun a => Ideal.Quotient.eq.2 (h a))
    have h₂ : Spec.map (CommRingCat.ofHom φ.hom.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (curveValue q hq)) ≫ hVa.fromSpec =
          Spec.map (CommRingCat.ofHom φ.hom.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (curveValue q' hq')) ≫ hVa.fromSpec := by
      rw [← Spec.map_comp_assoc, h₁, Spec.map_comp_assoc]
    rw [specMap_curveValue, specMap_curveValue] at h₂
    exact h₂
  exact Ideal.Quotient.eq.1 ((map_curveValue rfl hW ((testHom φ).left.preimage_mono hW) a).trans
    (map_curveValue e.symm hW' _ a).symm)

end Values

section Disc

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {D : PuncturedDiscData X} {V : X.left.Opens}

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
omit [IsAlgClosed k] in
/-- The closed points of a disc lie on the graphs of its points. -/
theorem exists_ker_graphValue_le_comap (hVa : IsAffineOpen V)
    (hV : ∀ q ∈ D.points, ⊤ ≤ q.left ⁻¹ᵁ V)
    {i : Spec (discRing D.tuple) ⟶ pullback X.hom (testScheme D.algebra).hom}
    (hi : IsDiscInclusion D.tuple i)
    (hW : ⊤ ≤ i ⁻¹ᵁ (pullback.fst X.hom (testScheme D.algebra).hom ⁻¹ᵁ V))
    (m : Ideal (discRing D.tuple)) (hm : m.IsMaximal) :
    ∃ p : {p // p ∈ D.points},
      RingHom.ker (graphValue p.1 (le_preimage_pointGraph p.1 (hV p.1 p.2))) ≤
        m.comap (i.appLE _ ⊤ hW ≫ (Scheme.ΓSpecIso (discRing D.tuple)).hom).hom := by
  have : IsAffineHom (pullback.fst X.hom (testScheme D.algebra).hom) :=
    MorphismProperty.pullback_fst (P := @IsAffineHom) _ _ inferInstance
  let W : (pullback X.hom (testScheme D.algebra).hom).affineOpens :=
    ⟨pullback.fst X.hom (testScheme D.algebra).hom ⁻¹ᵁ V, hVa.preimage _⟩
  let s : Spec (discRing D.tuple) := ⟨m, hm.isPrime⟩
  have hs : i s ∈ (graphsIdeal D.tuple).support := by
    by_contra h
    have h' : s ∈ i ⁻¹ᵁ (graphsIdeal D.tuple).support.compl := h
    rw [hi.preimage_compl_support] at h'
    refine h' fun r hr => ?_
    by_contra hrm
    obtain ⟨a, c, hc, hac⟩ := hm.exists_inv hrm
    refine hm.ne_top (Ideal.eq_top_of_isUnit_mem _ hc ?_)
    rw [show c = 1 + -(a * r) by rw [← hac]; ring]
    exact isUnit_one_add_of_mem_discKer (neg_mem (Ideal.mul_mem_left _ _ hr))
  rw [← SetLike.mem_coe, support_graphsIdeal] at hs
  obtain ⟨p, hp⟩ := Set.mem_iUnion.1 hs
  refine ⟨p, fun b hb => ?_⟩
  have h := (mem_range_pointGraph_iff p.1 W (le_preimage_pointGraph p.1 (hV p.1 p.2))
    (hW (trivial : s ∈ (⊤ : (Spec (discRing D.tuple)).Opens)))).1 hp b hb
  rw [mem_basicOpen_iff_notMem hW, not_not] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Functions less their values at a point are multiples of a coordinate less its value** on a
disc, when the coordinate takes other values at the points of the disc away from it. -/
theorem curveValue_sub_mem_span (hVa : IsAffineOpen V) (hV : ∀ q ∈ D.points, ⊤ ≤ q.left ⁻¹ᵁ V)
    {t : Γ(X.left, V)} (ht : IsCoordinate X.hom t) {q : testScheme D.algebra ⟶ X}
    (hq : ⊤ ≤ q.left ⁻¹ᵁ V)
    (hsep : ∀ p (hp : p ∈ D.points) (m : Ideal D.algebra) [m.IsPrime],
      curveValue p (hV p hp) t - curveValue q hq t ∈ m →
        ∀ a, curveValue p (hV p hp) a - curveValue q hq a ∈ m) (a : Γ(X.left, V)) :
    curveValue (discCurvePoint D) (le_preimage_discCurvePoint hV) a -
        D.baseHom (curveValue q hq a) ∈
      Ideal.span {curveValue (discCurvePoint D) (le_preimage_discCurvePoint hV) t -
        D.baseHom (curveValue q hq t)} := by
  obtain ⟨i, hi, e⟩ := exists_discCurvePoint_eq D
  have hW := hi.top_le_preimage _ (support_graphsIdeal_subset hV)
  have : IsAffineHom (pullback.fst X.hom (testScheme D.algebra).hom) :=
    MorphismProperty.pullback_fst (P := @IsAffineHom) _ _ inferInstance
  let W : (pullback X.hom (testScheme D.algebra).hom).affineOpens :=
    ⟨pullback.fst X.hom (testScheme D.algebra).hom ⁻¹ᵁ V, hVa.preimage _⟩
  rw [← productToDisc_fst hi e (le_preimage_discCurvePoint hV) hW t,
    ← productToDisc_fst hi e (le_preimage_discCurvePoint hV) hW a, ← productToDisc_snd hi hW,
    ← productToDisc_snd hi hW, ← map_sub, ← map_sub]
  have key := map_mem_span_of_separated (P := {p // p ∈ D.points})
    (v := fun p => graphValue p.1 (le_preimage_pointGraph p.1 (hV p.1 p.2)))
    (w := graphValue q (le_preimage_pointGraph q hq))
    (σ := (i.appLE W.1 ⊤ hW ≫ (Scheme.ΓSpecIso (discRing D.tuple)).hom).hom)
    (b := (pullback.fst X.hom (testScheme D.algebra).hom).app V a -
      (pullback.snd X.hom (testScheme D.algebra).hom).appLE ⊤ _ le_top
        ((Scheme.ΓSpecIso (CommRingCat.of D.algebra)).inv (curveValue q hq a)))
    (fun p r => ⟨_, graphValue_snd _ _ r⟩) ?_ (ker_graphValue_le_span_sup_sq q hVa hq ht)
    (exists_ker_graphValue_le_comap hVa hV hi hW) ?_ ?_
  · exact Ideal.mem_span_singleton'.2 (by
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 key
      exact ⟨(toPuncturedAt D.tuple D.puncturedLabels).hom c, (map_mul _ _ _).symm.trans
        (congrArg (toPuncturedAt D.tuple D.puncturedLabels).hom hc)⟩)
  · have := isClosedImmersion_graph q
    rw [ker_graphValue q W]
    exact fg_ideal_ker_section (pullback.snd X.hom (testScheme D.algebra).hom) _
      (pullback.lift_snd _ _ _) W
  · rintro p m hm hpm
    have h₁ := graphValue_fst p.1 (hV p.1 p.2) t
    have h₂ := graphValue_snd p.1 (le_preimage_pointGraph p.1 (hV p.1 p.2)) (curveValue q hq t)
    have ha := hsep p.1 p.2 m (by
      rw [map_sub] at hpm
      exact h₁ ▸ h₂ ▸ hpm)
    refine fun b => ?_
    have h := ringHom_ext_product (S := testScheme D.algebra) hVa
      (φ := (Ideal.Quotient.mk m).comp (graphValue p.1 (le_preimage_pointGraph p.1 (hV p.1 p.2))))
      (ψ := (Ideal.Quotient.mk m).comp (graphValue q (le_preimage_pointGraph q hq)))
      (fun a => ?_) fun r => ?_
    · exact Ideal.Quotient.eq.1 (RingHom.congr_fun h b)
    · refine Ideal.Quotient.eq.2 ?_
      rw [graphValue_fst, graphValue_fst]
      exact ha a
    · obtain ⟨r, rfl⟩ : ∃ r', (Scheme.ΓSpecIso (CommRingCat.of D.algebra)).inv r' = r :=
        ⟨_, ConcreteCategory.congr_hom (Scheme.ΓSpecIso _).hom_inv_id _⟩
      exact congrArg (Ideal.Quotient.mk m)
        ((graphValue_snd p.1 _ r).trans (graphValue_snd q _ r).symm)
  · rw [RingHom.mem_ker, map_sub, graphValue_fst q hq a, graphValue_snd, sub_self]

/-- **A coordinate less its value at a point of a disc is no zero divisor**, when it takes other
values at the points of the disc away from this one. -/
theorem curveValue_sub_mem_nonZeroDivisors (hVa : IsAffineOpen V)
    (hV : ∀ q ∈ D.points, ⊤ ≤ q.left ⁻¹ᵁ V) {t : Γ(X.left, V)} (ht : IsCoordinate X.hom t)
    {q : testScheme D.algebra ⟶ X} (hqD : q ∈ D.points)
    (hsep : ∀ p (hp : p ∈ D.points) (m : Ideal D.algebra) [m.IsPrime],
      curveValue p (hV p hp) t - curveValue q (hV q hqD) t ∈ m →
        ∀ a, curveValue p (hV p hp) a - curveValue q (hV q hqD) a ∈ m) :
    curveValue (discCurvePoint D) (le_preimage_discCurvePoint hV) t -
        D.baseHom (curveValue q (hV q hqD) t) ∈
      nonZeroDivisors (functionsFunctor.obj D : Type u) := by
  refine mem_nonZeroDivisors_of_injective (LanglandsTheory.pierce_injective D)
    (IsUnit.mem_nonZeroDivisors ?_)
  have h := isUnit_curveValue_sub (LanglandsSpectral.punctureAll D) hVa hV ht (hV q hqD)
    fun p hp m _ h => ⟨hqD, hsep p hp m h⟩
  have e := map_curveValue_sub (LanglandsTheory.pierce D) hV hV
    ((congrArg (· ≫ q) (PuncturedDiscData.testHom_id D.algebra)).trans (Category.id_comp q))
    (hV q hqD) (hV q hqD) t
  exact e.symm ▸ h

end Disc

section Labels

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {ρ : FactorisationOperation.{w}} {R : CommAlgCat.{u} k}
  {x : Label ρ → (testScheme R ⟶ X)}

variable (x) in
/-- The disc of a node in that around all labels. -/
@[reducible] def nodeHom (n : ChainNode ρ) : LanglandsTheory.labelsDisc x ∅ ⟶ n.disc x where
  map := 𝟙 R
  exists_eq q hq := by
    obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact ⟨x i, (ChainNode.mem_pointsAt _).2 ⟨i, trivial, rfl⟩,
      (congrArg (· ≫ x i) (PuncturedDiscData.testHom_id R)).trans (Category.id_comp _)⟩
  mem_punctured p hp := by
    obtain ⟨i, hi, -⟩ := (ChainNode.mem_pointsAt _).1 hp
    exact hi.elim

variable (hx : IsClusterDisjoint X (colour ρ) x)

/-- Units on the disc around all labels restrict to those of all nodes. -/
def DiscUnits.ofUnit (u : (functionsFunctor.obj (LanglandsTheory.labelsDisc x ∅) : Type u)ˣ) :
    DiscUnits hx where
  unit n := mapUnit (nodeHom x n) u
  map_unit {n n'} h := by
    have e : nodeHom x n ≫ ChainNode.discHom hx h = nodeHom x n' :=
      PuncturedDiscData.Hom.ext (Category.id_comp _)
    refine Units.ext ?_
    rw [← e]
    exact (congrArg (fun φ => φ.hom (u : _)) (functionsFunctor.map_comp (nodeHom x n)
      (ChainNode.discHom hx h))).symm

variable {V V' : X.left.Opens}

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The points of a disc at points with labels lie in an open that contains all of these. -/
theorem le_preimage_of_mem_labelsDisc (hV : ∀ j, ⊤ ≤ (x j).left ⁻¹ᵁ V) :
    ∀ q ∈ (LanglandsTheory.labelsDisc x ∅).points, ⊤ ≤ q.left ⁻¹ᵁ V := fun q hq => by
  obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
  exact hV i

/-- On the disc around all labels a coordinate less its value at one of them is a multiple of any
other one that separates the labels. -/
theorem curveValue_sub_mem_span_of_isSeparatedBy (hVa : IsAffineOpen V) (hVa' : IsAffineOpen V')
    (hV : ∀ j, ⊤ ≤ (x j).left ⁻¹ᵁ V) (hV' : ∀ j, ⊤ ≤ (x j).left ⁻¹ᵁ V') {t : Γ(X.left, V)}
    (ht : IsCoordinate X.hom t) (hsep : IsSeparatedBy hV t) (a : Γ(X.left, V')) (j : Label ρ) :
    curveValue (discCurvePoint (LanglandsTheory.labelsDisc x ∅))
        (le_preimage_discCurvePoint (le_preimage_of_mem_labelsDisc hV')) a -
        (LanglandsTheory.labelsDisc x ∅).baseHom (curveValue (x j) (hV' j) a) ∈
      Ideal.span {curveValue (discCurvePoint (LanglandsTheory.labelsDisc x ∅))
          (le_preimage_discCurvePoint (le_preimage_of_mem_labelsDisc hV)) t -
        (LanglandsTheory.labelsDisc x ∅).baseHom (curveValue (x j) (hV j) t)} := by
  have : X.left.IsSeparated :=
    ⟨by rw [terminal.hom_ext (terminal.from X.left) (X.hom ≫ terminal.from _)]; infer_instance⟩
  have hW := hVa.inf hVa'
  have hx : ∀ i, ⊤ ≤ (x i).left ⁻¹ᵁ (V ⊓ V') := fun i => le_inf (hV i) (hV' i)
  have h := curveValue_sub_mem_span (D := LanglandsTheory.labelsDisc x ∅) hW
    (le_preimage_of_mem_labelsDisc hx) (ht.res hVa hW inf_le_left) (hx j)
    (fun p hp m _ hm => ?_) (X.left.presheaf.map (homOfLE inf_le_right).op a)
  · simpa only [curveValue_res] using h
  · obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hp
    rw [curveValue_res, curveValue_res] at hm
    exact curveValue_sub_mem_of_forall hVa (hV i) (hV j) (hsep i j m hm) (hx i) (hx j)

variable {hx} in
/-- A coordinate less its value at a label of a node is no zero divisor on its disc. -/
theorem coordinateFunctions_mem_nonZeroDivisors (hVa : IsAffineOpen V)
    (hV : ∀ j, ⊤ ≤ (x j).left ⁻¹ᵁ V) {t : Γ(X.left, V)} (ht : IsCoordinate X.hom t)
    (hsep : IsSeparatedBy hV t) {j : Label ρ} {n : ChainNode ρ} (hj : j ∈ n.support) :
    (coordinateFunctions hx hVa hV ht hsep).fn j n ∈ nonZeroDivisors (NodeFunctions x n) :=
  curveValue_sub_mem_nonZeroDivisors hVa (le_preimage_of_mem_disc hV n) ht
    ((ChainNode.mem_pointsAt _).2 ⟨j, hj, rfl⟩) fun p hp m _ hm => by
      obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hp
      exact hsep i j m hm

/-- **Two coordinates less their values at the points with labels differ by units** on the discs of
all nodes. -/
theorem exists_discUnits_eq_mul (hVa : IsAffineOpen V) (hVa' : IsAffineOpen V')
    (hV : ∀ j, ⊤ ≤ (x j).left ⁻¹ᵁ V) (hV' : ∀ j, ⊤ ≤ (x j).left ⁻¹ᵁ V') {t : Γ(X.left, V)}
    {t' : Γ(X.left, V')} (ht : IsCoordinate X.hom t) (ht' : IsCoordinate X.hom t')
    (hsep : IsSeparatedBy hV t) (hsep' : IsSeparatedBy hV' t') (j : Label ρ) :
    ∃ g : DiscUnits hx, ∀ n, (coordinateFunctions hx hVa' hV' ht' hsep').fn j n =
      (coordinateFunctions hx hVa hV ht hsep).fn j n * (g.unit n : NodeFunctions x n) := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1
    (curveValue_sub_mem_span_of_isSeparatedBy hVa hVa' hV hV' ht hsep t' j)
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1
    (curveValue_sub_mem_span_of_isSeparatedBy hVa' hVa hV' hV ht' hsep' t j)
  have hj : x j ∈ (LanglandsTheory.labelsDisc x ∅).points :=
    (ChainNode.mem_pointsAt _).2 ⟨j, trivial, rfl⟩
  have h0 := curveValue_sub_mem_nonZeroDivisors hVa (le_preimage_of_mem_labelsDisc hV) ht hj
    fun p hp m _ hm => by
      obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hp
      exact hsep i j m hm
  have hcd : c * d = 1 := by
    refine mul_cancel_left_mem_nonZeroDivisors h0 |>.1 ?_
    rw [mul_one]
    conv_rhs => rw [← hd, ← hc]
    ring
  refine ⟨.ofUnit hx (Units.mkOfMulEqOne c d hcd), fun n => ?_⟩
  have e : ∀ {U : X.left.Opens} (hU : ∀ j, ⊤ ≤ (x j).left ⁻¹ᵁ U) (s : Γ(X.left, U)),
      (functionsFunctor.map (nodeHom x n)).hom (curveValue (discCurvePoint _)
        (le_preimage_discCurvePoint (le_preimage_of_mem_labelsDisc hU)) s -
          (LanglandsTheory.labelsDisc x ∅).baseHom (curveValue (x j) (hU j) s)) =
        curveValue (discCurvePoint (n.disc x))
          (le_preimage_discCurvePoint (le_preimage_of_mem_disc hU n)) s -
            (n.disc x).baseHom (curveValue (x j) (hU j) s) := fun hU s =>
    map_curveValue_sub (nodeHom x n) (le_preimage_of_mem_labelsDisc hU)
      (le_preimage_of_mem_disc hU n)
      ((congrArg (· ≫ x j) (PuncturedDiscData.testHom_id R)).trans (Category.id_comp _)) (hU j)
      (hU j) s
  refine (e hV' t').symm.trans (Eq.trans ?_ (congrArg (· * _) (e hV t)))
  rw [← hc, map_mul, mul_comm]
  rfl

end Labels

end SatakeTheory
