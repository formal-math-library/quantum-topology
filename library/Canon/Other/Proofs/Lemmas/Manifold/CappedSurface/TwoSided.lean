import Canon.Other.Proofs.Lemmas.Knot.SeifertCollar.Collar
import Canon.Other.Proofs.Lemmas.Manifold.Bicollar.Sides
import Canon.Other.Proofs.Lemmas.Manifold.CappedSurface.Collapse
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalClassDegree
import Canon.Other.Proofs.Lemmas.Manifold.PuncturedSurface.Rank
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingUnique
import Canon.Other.Proofs.Lemmas.Knot.SphereThree
import Canon.Other.Proofs.Knot.SeifertSurface

/-!
# A capped-off Seifert surface is two-sided

The complement of the core of a tube maps openly and injectively into a filling of the exterior
of the tube, radially on the tube. The image of a surface meeting the tube in a collar is its
capped-off surface without the centre of the meridian disc, so a Seifert surface caps off to a
two-sided surface.

## Main results

* `Canon.IsCappedOffSurface.exists_embedding_compl`
* `Canon.IsCappedOffSurface.isTwoSided`
-/

noncomputable section

open Set Topology

namespace Canon

variable {N : Type*} [TopologicalSpace N]

/-- Off the core of the tube a surface and its capped-off surface correspond under an open
embedding of the complement of the core; the capped-off surface has one point more, at which it
is bicollared. -/
theorem IsCappedOffSurface.exists_embedding_compl {τ : SolidTorus → SphereThree}
    {A : Set SphereThree} {Q : Set N} (hN : manifoldInterior 3 N = univ)
    (h : IsCappedOffSurface τ A Q) :
    ∃ (p : N) (hp : p ∈ Q) (Φ : ↥(tubeCore τ)ᶜ → N), IsOpenEmbedding Φ ∧
      Φ '' {x | (x : SphereThree) ∈ A} = Q \ {p} ∧
      ∃ U : Set Q, IsOpen U ∧ (⟨p, hp⟩ : Q) ∈ U ∧
        ∃ c : U × Ioo (-1 : ℝ) 1 → N, IsOpenEmbedding c ∧ ∀ u : U, c (u, ⟨0, by simp⟩) = u.1 := by
  obtain ⟨-, hτ, j, g, hf, hcol, hglue, rfl⟩ := h
  classical
  have T := (hτ.isTube ()).isEmbedding
  let e := T.toHomeomorph
  have hE : IsClosed (knotExterior τ) := (hτ.isTube ()).isClosed_knotExterior
  have memE : ∀ x : SphereThree, x ∉ knotExterior τ ↔ ∃ p ∈ SolidTorus.openPart, τ p = x := by
    intro x; simp [knotExterior, tubeExterior]
  obtain ⟨φ, hφ⟩ := hf.exists_gluingMap ()
  have hh := hf.isClosedEmbedding_solidTorus ()
  have hunion : ∀ x, x ∈ range j ∨ x ∈ range (g ()) := fun x =>
    (hf.union_eq_univ.ge (mem_univ x)).imp id fun h => (mem_iUnion.1 h).choose_spec
  have outside : ∀ q : SolidTorus, ‖(q.2 : ℂ)‖ < 1 → g () q ∉ range j := fun q hq hqj => by
    obtain ⟨-, ⟨t, rfl⟩, ht⟩ := (hf.inter_eq ()).subset ⟨hqj, q, rfl⟩
    rw [← hh.injective ht] at hq
    exact absurd hq (SolidTorus.boundaryMap_notMem_openPart t)
  -- the gluing extended radially to the solid torus, with a value on the core of no meaning
  let unit : ℂ → Circle := fun w => if hw : w = 0 then 1 else
    ⟨w / (‖w‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp [hw])⟩
  have hunit : ∀ w : ℂ, w ≠ 0 → (‖w‖ : ℂ) * unit w = w := fun w hw => by
    rw [show (unit w : ℂ) = w / (‖w‖ : ℂ) by simp [unit, hw]]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw))
  let k : SolidTorus → SolidTorus := fun q => ((φ.symm (q.1, unit q.2)).1,
    ⟨(‖(q.2 : ℂ)‖ : ℂ) * (φ.symm (q.1, unit q.2)).2, by
      simpa [Circle.norm_coe] using mem_closedBall_zero_iff.1 q.2.2⟩)
  have hknorm : ∀ q, ‖((k q).2 : ℂ)‖ = ‖(q.2 : ℂ)‖ := fun q => by simp [k, Circle.norm_coe]
  have hkbd : ∀ t, k (SolidTorus.boundaryMap t) = SolidTorus.boundaryMap (φ.symm t) := fun t => by
    have : unit ((SolidTorus.boundaryMap t).2 : ℂ) = t.2 := Subtype.ext <| by
      have := hunit _ (show ((SolidTorus.boundaryMap t).2 : ℂ) ≠ 0 from Circle.coe_ne_zero t.2)
      simpa [SolidTorus.boundaryMap, Circle.norm_coe] using this
    simp only [k, this]
    simp [SolidTorus.boundaryMap, Circle.norm_coe]
  have hkj : ∀ t, g () (k (SolidTorus.boundaryMap t)) = j (hτ.boundaryTorus () t) := fun t => by
    rw [hkbd, ← hφ, φ.apply_symm_apply]
  let Φ : ↥(tubeCore τ)ᶜ → N := fun x =>
    if hx : (x : SphereThree) ∈ knotExterior τ then j ⟨x, hx⟩
    else if hb : (x : SphereThree) ∈ range τ then g () (k (e.symm ⟨x, hb⟩))
    else g () (SolidTorus.core 1)
  have fE : ∀ (x : ↥(tubeCore τ)ᶜ) (hx : (x : SphereThree) ∈ knotExterior τ), Φ x = j ⟨x, hx⟩ :=
    fun x hx => dite_cond_eq_true (eq_true hx)
  have fT : ∀ (x : ↥(tubeCore τ)ᶜ) p, τ p = x → Φ x = g () (k p) := fun x p hp => by
    have hb : (x : SphereThree) ∈ range τ := ⟨p, hp⟩
    have hep : e.symm ⟨x, hb⟩ = p := e.injective (by
      rw [e.apply_symm_apply]; exact Subtype.ext hp.symm)
    by_cases hx : (x : SphereThree) ∈ knotExterior τ
    · obtain ⟨_, ⟨t, rfl⟩, ht⟩ := (hτ.isTube ()).knotExterior_inter_range.subset ⟨hx, hb⟩
      obtain rfl := T.injective (hp.trans ht.symm)
      rw [fE x hx, hkj]
      exact congrArg j (Subtype.ext hp.symm)
    · simp only [Φ, dif_neg hx, dif_pos hb, hep]
  have hne : ∀ (x : ↥(tubeCore τ)ᶜ) p, τ p = x → (p.2 : ℂ) ≠ 0 := fun x p hp h0 =>
    x.2 ⟨p.1, (congrArg τ (Prod.ext rfl (Subtype.ext h0.symm) : SolidTorus.core p.1 = p)).trans hp⟩
  have tube : ∀ x : ↥(tubeCore τ)ᶜ, (x : SphereThree) ∉ knotExterior τ →
      ∃ p : SolidTorus, τ p = x ∧ ‖(p.2 : ℂ)‖ < 1 := fun x hx => by
    obtain ⟨p, hp, hpe⟩ := (memE _).1 hx
    exact ⟨p, hpe, hp⟩
  have hcont : Continuous Φ := by
    rw [← continuousOn_univ, show (univ : Set ↥(tubeCore τ)ᶜ) =
      {x : ↥(tubeCore τ)ᶜ | (x : SphereThree) ∈ knotExterior τ} ∪
        {x : ↥(tubeCore τ)ᶜ | (x : SphereThree) ∈ range τ} from (eq_univ_of_forall fun x =>
          (em _).imp id fun hx => let ⟨p, hp, _⟩ := tube x hx; ⟨p, hp⟩).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hE.preimage continuous_subtype_val)
      ((isCompact_range T.continuous).isClosed.preimage continuous_subtype_val)
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (hf.isClosedEmbedding.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)).congr
          fun x => (fE x.1 x.2).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      let back : {x : ↥(tubeCore τ)ᶜ | (x : SphereThree) ∈ range τ} →
          {q : SolidTorus // (q.2 : ℂ) ≠ 0} := fun x => ⟨e.symm ⟨x.1, x.2⟩,
        hne x.1 _ (congrArg Subtype.val (e.apply_symm_apply ⟨_, x.2⟩))⟩
      have hu : Continuous fun q : {q : SolidTorus // (q.2 : ℂ) ≠ 0} => unit (q.1.2 : ℂ) := by
        refine IsEmbedding.subtypeVal.continuous_iff.2 ?_
        refine Continuous.congr ((continuous_subtype_val.comp (continuous_snd.comp
          continuous_subtype_val)).div (g := fun q : {q : SolidTorus // (q.2 : ℂ) ≠ 0} =>
            ((‖(q.1.2 : ℂ)‖ : ℝ) : ℂ)) ?_ fun q => ?_) fun q => ?_
        · exact Complex.continuous_ofReal.comp (continuous_norm.comp
            (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
        · exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 q.2)
        · show _ = ((unit (q.1.2 : ℂ) : Circle) : ℂ)
          rw [show ((unit (q.1.2 : ℂ) : Circle) : ℂ) = (q.1.2 : ℂ) / (‖(q.1.2 : ℂ)‖ : ℂ) by
            have hq0 : (q.1.2 : ℂ) ≠ 0 := q.2
            simp [unit, hq0]]
          rfl
      have hk : Continuous fun q : {q : SolidTorus // (q.2 : ℂ) ≠ 0} => k q.1 := by
        have hφ' := φ.symm.continuous.comp
          ((continuous_fst.comp continuous_subtype_val).prodMk hu)
        exact (continuous_fst.comp hφ').prodMk
          (Continuous.subtype_mk ((Complex.continuous_ofReal.comp
          (continuous_norm.comp (continuous_subtype_val.comp (continuous_snd.comp
            continuous_subtype_val)))).mul (continuous_subtype_val.comp
              (continuous_snd.comp hφ'))) _)
      refine (hh.continuous.comp (hk.comp ((e.symm.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun x => x.2)).subtype_mk
          fun x => (back x).2))).congr fun x => (fT x.1 _ ?_).symm
      exact congrArg Subtype.val (e.apply_symm_apply ⟨_, x.2⟩)
  have hinj : Function.Injective Φ := fun x y hxy => by
    by_cases hx : (x : SphereThree) ∈ knotExterior τ <;>
      by_cases hy : (y : SphereThree) ∈ knotExterior τ
    · rw [fE x hx, fE y hy] at hxy
      exact Subtype.ext (congrArg Subtype.val (hf.isClosedEmbedding.injective hxy) :)
    · obtain ⟨p, hp, hp1⟩ := tube y hy
      exact absurd ⟨_, (fE x hx).symm.trans (hxy.trans (fT y p hp))⟩
        (outside (k p) (by rwa [hknorm]))
    · obtain ⟨p, hp, hp1⟩ := tube x hx
      exact absurd ⟨_, (fE y hy).symm.trans (hxy.symm.trans (fT x p hp))⟩
        (outside (k p) (by rwa [hknorm]))
    obtain ⟨p, hp, -⟩ := tube x hx
    obtain ⟨q, hq, -⟩ := tube y hy
    have hpq := hh.injective ((fT x p hp).symm.trans (hxy.trans (fT y q hq)))
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hpq
    have hn : ‖(p.2 : ℂ)‖ = ‖(q.2 : ℂ)‖ := by rw [← hknorm, hpq, hknorm]
    have h2' := congrArg (fun v : ClosedDisc => (v : ℂ)) h2
    simp only [k, ← hn] at h2'
    have h2'' := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne x p hp))) h2'
    obtain ⟨hz, hw⟩ := Prod.ext_iff.1 (φ.symm.injective (Prod.ext h1 (Subtype.ext h2'') :
      φ.symm (p.1, unit p.2) = φ.symm (q.1, unit q.2)))
    refine Subtype.ext (hp.symm.trans ((congrArg τ (Prod.ext hz (Subtype.ext ?_))).trans hq))
    rw [← hunit _ (hne x p hp), ← hunit _ (hne y q hq), hn,
      show unit (p.2 : ℂ) = unit q.2 from hw]
  have hcore : IsOpen (tubeCore τ)ᶜ :=
    (isCompact_range (T.continuous.comp (Continuous.prodMk continuous_id continuous_const :
      Continuous SolidTorus.core))).isClosed.isOpen_compl
  have hint : ∀ x : ↥(tubeCore τ)ᶜ, x ∈ manifoldInterior 3 ↥(tubeCore τ)ᶜ := fun x => by
    have : Nonempty (TopologicalSpace.Opens.mk _ hcore) := ⟨x⟩
    exact ⟨(chartAt (EuclideanSpace ℝ (Fin 3)) (x : SphereThree)).subtypeRestr this,
      by simp [OpenPartialHomeomorph.subtypeRestr_source]⟩
  -- the longitude is glued to the meridian
  have hlong : ∀ z : Circle, (φ.symm (z, 1)).1 = 1 := fun z => by
    obtain ⟨_, ⟨t, ht, rfl⟩, he⟩ := hglue.symm.subset (mem_image_of_mem j
      (show hτ.boundaryTorus () (z, 1) ∈ {x : knotExterior τ | (x : SphereThree) ∈
        τ '' (SolidTorus.boundaryMap '' SolidTorus.longitude)} from ⟨_, ⟨(z, 1), rfl, rfl⟩, rfl⟩))
    rw [← hkj, hkbd] at he
    rw [← SolidTorus.boundaryMap_injective (hh.injective he)]
    exact ht
  have hreal : ∀ (z : Circle) (q : SolidTorus), (q.2 : ℂ) ≠ 0 → q.1 = z →
      (q.2 : ℂ) = (‖(q.2 : ℂ)‖ : ℂ) → (k q).1 = 1 := fun z q h0 hz hr => by
    have : unit (q.2 : ℂ) = 1 := Subtype.ext <| by
      have := hunit _ h0
      rw [Circle.coe_one]
      refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)) ?_
      rw [this, mul_one, ← hr]
    simp only [k, this, hlong]
  set p := g () (1, ⟨0, by simp⟩)
  have hpj : p ∉ range j := outside _ (by simp)
  refine ⟨p, Or.inr ⟨_, rfl, rfl⟩, Φ, .of_continuous_injective_isOpenMap hcont hinj
    (isOpenMap_of_injective_interior hint (fun y => hN ▸ mem_univ y) hcont hinj), ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxE : (x : SphereThree) ∈ knotExterior τ
      · rw [fE x hxE]
        exact ⟨Or.inl ⟨⟨x, hxE⟩, hx, rfl⟩, fun h => hpj ⟨_, h⟩⟩
      · obtain ⟨q, hq, -⟩ := tube x hxE
        obtain ⟨q', ⟨r, hr, hre⟩, hq'⟩ := hcol.subset ⟨hx, q, hq⟩
        obtain rfl := T.injective (hq'.trans hq.symm)
        rw [fT x q' hq]
        refine ⟨Or.inr ⟨k q', hreal q'.1 q' (hne x q' hq) rfl (by simp [hre, abs_of_nonneg hr.1]),
          rfl⟩, fun h => hne x q' hq (norm_eq_zero.1 ?_)⟩
        rw [← hknorm, hh.injective h]
        simp
    · rintro ⟨⟨x, hx, rfl⟩ | ⟨⟨u, v⟩, rfl, rfl⟩, hyp⟩
      · exact ⟨⟨x, IsTube.notMem_tubeCore_of_mem_knotExterior x.2⟩, hx, fE _ x.2⟩
      have hv : (v : ℂ) ≠ 0 := fun hv => hyp (congrArg (g ()) (Prod.ext rfl (Subtype.ext hv)))
      obtain ⟨x, ⟨-, ⟨⟨z, o⟩, ho, rfl⟩, hxe⟩, hxj⟩ := hglue.subset
        ⟨SolidTorus.boundaryMap (1, unit v), ⟨(1, unit v), rfl, rfl⟩, rfl⟩
      obtain rfl : o = 1 := ho
      have hzv : φ.symm (z, 1) = (1, unit v) := SolidTorus.boundaryMap_injective (hh.injective (by
        rw [← hkbd, hkj, ← hxj]
        exact congrArg j (Subtype.ext hxe)))
      have hv1 := mem_closedBall_zero_iff.1 v.2
      let q : SolidTorus := (z, ⟨(‖(v : ℂ)‖ : ℂ), by simpa using hv1⟩)
      have hq0 : (q.2 : ℂ) ≠ 0 := by simpa [q] using hv
      have hqA : τ q ∈ A := (hcol.symm.subset ⟨q, ⟨_, ⟨norm_nonneg _, hv1⟩, rfl⟩, rfl⟩).1
      have hqc : τ q ∈ (tubeCore τ)ᶜ := fun ⟨w, hw⟩ => hq0 (by
        rw [← T.injective hw]; simp [SolidTorus.core])
      refine ⟨⟨τ q, hqc⟩, hqA, (fT _ q rfl).trans (congrArg (g ()) ?_)⟩
      have hu1 : unit (q.2 : ℂ) = 1 := Subtype.ext (by
        simp [unit, q, hv, Complex.norm_real])
      simp only [k, hu1]
      refine Prod.ext (show (φ.symm (z, 1)).1 = 1 by rw [hzv]) (Subtype.ext ?_)
      show (‖((‖(v : ℂ)‖ : ℝ) : ℂ)‖ : ℂ) * _ = _
      rw [show (φ.symm (q.1, 1)).2 = unit v from congrArg Prod.snd hzv, Complex.norm_real,
        norm_norm]
      exact hunit _ hv
  set Q := j '' {x | (x : SphereThree) ∈ A} ∪ g () '' {p | p.1 = 1}
  let D : Set ClosedDisc := {v | ‖(v : ℂ)‖ < 1}
  let U : Set Q := {y | (y : N) ∉ range j}
  let m : D → U := fun v => ⟨⟨g () (1, v.1), Or.inr ⟨_, rfl, rfl⟩⟩, outside _ v.2⟩
  have hm : IsEmbedding m := by
    refine IsEmbedding.of_comp (f := m) (g := fun y : U => (y.1 : N)) ?_ (by fun_prop) ?_
    · exact ((hh.continuous.comp (by fun_prop)).subtype_mk _).subtype_mk _
    · exact hh.isEmbedding.comp ((isEmbedding_prodMkRight (1 : Circle)).comp IsEmbedding.subtypeVal)
  have hsurj : Function.Surjective m := by
    rintro ⟨⟨y, hy1⟩, hy⟩
    rcases id hy1 with ⟨x, -, rfl⟩ | ⟨⟨u, v⟩, hu, rfl⟩
    · exact absurd (mem_range_self x) hy
    · obtain rfl : u = 1 := hu
      refine ⟨⟨v, (mem_closedBall_zero_iff.1 v.2).lt_of_ne fun h => hy ?_⟩, rfl⟩
      have : ((1 : Circle), v) =
          SolidTorus.boundaryMap (1, ⟨v, mem_sphere_zero_iff_norm.2 h⟩) := rfl
      show g () (1, v) ∈ range j
      rw [this, ← hφ]
      exact mem_range_self _
  let θ : U ≃ₜ D := (hm.toHomeomorphOfSurjective hsurj).symm
  refine ⟨U, hf.isClosedEmbedding.isClosed_range.isOpen_compl.preimage continuous_subtype_val,
    hpj, fun q => g () (Circle.exp q.2, (θ q.1).1), ?_, fun y => ?_⟩
  · have hexp : IsOpenEmbedding fun t : Ioo (-1 : ℝ) 1 => Circle.exp t :=
      .of_continuous_injective_isOpenMap (by fun_prop)
        (fun s t h => Subtype.ext <| by
          obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 h
          have h1 : ((l : ℤ) : ℝ) < 1 := by
            nlinarith [Real.two_le_pi, s.2.1, s.2.2, t.2.1, t.2.2]
          have h2 : (-1 : ℝ) < l := by
            nlinarith [Real.two_le_pi, s.2.1, s.2.2, t.2.1, t.2.2]
          norm_cast at h1 h2
          obtain rfl : l = 0 := by omega
          simpa using hl)
        (isLocalHomeomorph_circleExp.isOpenMap.comp isOpen_Ioo.isOpenMap_subtype_val)
    have hDo : IsOpen D := isOpen_lt (by fun_prop) continuous_const
    have hgo : IsOpenEmbedding fun x : SolidTorus.openPart => g () x := by
      have hrange : range (fun x : SolidTorus.openPart => g () x) = (range j)ᶜ := by
        refine Subset.antisymm (range_subset_iff.2 fun x => outside _ x.2) fun y hy => ?_
        obtain ⟨x, rfl⟩ := (hunion y).resolve_left hy
        refine ⟨⟨x, ?_⟩, rfl⟩
        refine (openPart_union_range_boundaryMap ▸ mem_univ x :
          x ∈ SolidTorus.openPart ∪ range SolidTorus.boundaryMap).resolve_right ?_
        rintro ⟨t, rfl⟩
        exact hy ⟨_, hφ t⟩
      exact ⟨hh.isEmbedding.comp IsEmbedding.subtypeVal,
        hrange ▸ hf.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    let w : U × Ioo (-1 : ℝ) 1 → SolidTorus.openPart := fun q =>
      ⟨(Circle.exp q.2, (θ q.1).1), (θ q.1).2⟩
    have hw : IsOpenEmbedding w := by
      refine (((isOpen_lt (by fun_prop) continuous_const :
        IsOpen SolidTorus.openPart)).isOpenEmbedding_subtypeVal.of_comp_iff w).1 ?_
      exact (hexp.prodMap (hDo.isOpenEmbedding_subtypeVal.comp θ.isOpenEmbedding)).comp
        (Homeomorph.prodComm _ _).isOpenEmbedding
    exact hgo.comp hw
  · show g () (Circle.exp 0, _) = _
    rw [Circle.exp_zero]
    exact congrArg (fun y : U => (y.1 : N)) (θ.symm_apply_apply y)

/-- A Seifert surface caps off to a two-sided surface. -/
theorem IsCappedOffSurface.isTwoSided {N : Type} [TopologicalSpace N]
    (hN : IsClosedTopologicalManifold 3 N) {L : Link} {F : SeifertSurface L}
    {τ : SolidTorus → SphereThree} {Q : Set N} (hK : tubeCore τ = L.sphereImage)
    (h : IsCappedOffSurface τ (toSphereThree '' F.carrier) Q) : IsTwoSided Q := by
  have := hN.t2Space
  have := hN.secondCountable
  obtain ⟨g, hA, -⟩ := h.1
  have hQ := h.isSurfaceOfType hA
  have hQc : IsCompact Q := isCompact_iff_compactSpace.2 hQ.compactSpace
  obtain ⟨inst⟩ := IsClosedTopologicalManifold.exists_chartedSpace (n := 2) (M := Q)
    ⟨hQ.compactSpace, inferInstance, inferInstance, eq_univ_of_forall hQ.mem_manifoldInterior⟩
  obtain ⟨p, hp, Φ, hΦ, hΦA, U, hU, hpU, c, hc, hc₀⟩ :=
    h.exists_embedding_compl hN.interior_eq_univ
  refine isTwoSided_of_diff_singleton hN.interior_eq_univ hQc hp ?_ hU hpU hc hc₀
  obtain ⟨δ, ⟨hinj, hcol⟩, hδ⟩ := (F.eventually_collar.and self_mem_nhdsWithin).exists
  replace hδ : (0 : ℝ) < δ := hδ
  have hscale : ∀ t : Ioo (-1 : ℝ) 1, δ * (t : ℝ) ∈ Ioo (-δ) δ := fun t =>
    ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩
  let sc : Ioo (-1 : ℝ) 1 → Ioo (-δ) δ := fun t => ⟨δ * t, hscale t⟩
  have hsc : IsOpenEmbedding sc := by
    refine ((isOpen_Ioo (a := -δ) (b := δ)).isOpenEmbedding_subtypeVal.of_comp_iff sc).1 ?_
    exact (Homeomorph.mulLeft₀ δ hδ.ne').isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal
  have hcompl : ∀ q : ↥(F.carrier \ L.image) × ↥(Ioo (-δ) δ),
      toSphereThree (F.pushOff q.2 (q.1 : EuclideanSpace ℝ (Fin 3))) ∈ (tubeCore τ)ᶜ :=
    fun q hq => by
    obtain ⟨x, hx, he⟩ := hK.subset hq
    exact F.pushOff_notMem_image hinj q.1.2 q.2.2 (toSphereThree_injective he ▸ hx)
  have hcore : IsOpen (tubeCore τ)ᶜ := by rw [hK]; exact L.isClosed_sphereImage.isOpen_compl
  have hlift : IsOpenEmbedding fun q => (⟨_, hcompl q⟩ : ↥(tubeCore τ)ᶜ) :=
    (hcore.isOpenEmbedding_subtypeVal.of_comp_iff _).1 (isOpenEmbedding_toSphereThree.comp hcol)
  have hpush : ∀ x, F.pushOff 0 x = x := fun x => by simp [SeifertSurface.pushOff]
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  let m : ↥(F.carrier \ L.image) → N := fun x => Φ ⟨_, hcompl (x, ⟨0, h0⟩)⟩
  have hm : IsEmbedding m := hΦ.isEmbedding.comp (hlift.isEmbedding.comp (isEmbedding_prodMkLeft _))
  have hrange : range m = Q \ {p} := by
    rw [← hΦA]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨x, x.2.1, congrArg toSphereThree (hpush x).symm⟩, rfl⟩
    · rintro ⟨z, ⟨x, hx, hxz⟩, rfl⟩
      have hxL : x ∉ L.image := fun hxL => z.2 (hK.symm.subset ⟨x, hxL, hxz⟩)
      exact ⟨⟨x, hx, hxL⟩, congrArg Φ (Subtype.ext
        ((congrArg toSphereThree (hpush x)).trans hxz))⟩
  let θ : ↥(Q \ {p}) ≃ₜ ↥(F.carrier \ L.image) :=
    ((hm.toHomeomorph).trans (Homeomorph.setCongr hrange)).symm
  refine ⟨fun q => Φ ⟨_, hcompl (θ q.1, sc q.2)⟩,
    hΦ.comp (hlift.comp (θ.isOpenEmbedding.prodMap hsc)), fun x => ?_⟩
  have hsc0 : sc ⟨0, by simp⟩ = ⟨0, h0⟩ := Subtype.ext (mul_zero δ)
  have : m (θ x) = x := congrArg Subtype.val (θ.symm_apply_apply x)
  simpa only [hsc0] using this

end Canon
