/-
The `B`-manifolds on basics are the objects of `B`.
-/
import Canon.Lemmas.InfinityCat.EquivalentOverPullback
import Canon.Lemmas.StratifiedFactorization.Proofs.MfldPullback

/-!
# The `B`-manifolds on basics are the objects of `B`

A structure on a basic `U` has a value on `U` itself, an object of `B` over `U`.  As `U` is final
among the basics over it, the structure is determined by this value up to homotopy, and every
object of `B` over `U` is one.  So the full subcategory of `Mfld(B)` on the manifolds whose space is
a basic is equivalent to `B` over the basics.

## Main results

* `BManifold.exists_isEquivalenceOver_isBasic`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
  InfinityCat

noncomputable section

namespace BManifold

variable {B : CategoryOfBasics} {A : SSet.{1}}

namespace basicsOver

variable (q : A ⟶ bscNerve)

/-- A basic over itself. -/
def self : A ⟶ basicsOver (q ≫ bscNerveι) :=
  pack _ q (𝟙 A) (fst _ _ ≫ q ≫ bscNerveι) (ι₀_fst_assoc _ _)
    (by rw [ι₁_fst_assoc, Category.id_comp])

/-- The basic of a basic over itself. -/
theorem self_toBsc : self q ≫ toBsc _ = q :=
  pack_toBsc (σ := q ≫ bscNerveι) _ _ _ _ _

/-- The point below a basic over itself. -/
theorem self_base : self q ≫ base _ = 𝟙 A :=
  pack_base (σ := q ≫ bscNerveι) _ _ _ _ _

/-- The homotopy of a basic over itself is constant. -/
theorem whiskerRight_self_homotopy : self q ▷ Δ[1] ≫ homotopy _ = fst _ _ ≫ q ≫ bscNerveι :=
  whiskerRight_pack_homotopy (σ := q ≫ bscNerveι) _ _ _ _ _

/-- The basics over basics contract to the basics over themselves. -/
theorem exists_contraction :
    ∃ (K : basicsOver (q ≫ bscNerveι) ⊗ Δ[1] ⟶ bscNerve)
      (c : basicsOver (q ≫ bscNerveι) ⊗ Δ[1] ⟶ basicsOver (q ≫ bscNerveι)),
      K ≫ bscNerveι = homotopy _ ∧ c ≫ toBsc _ = K ∧ ι₀ ≫ c = 𝟙 _ ∧ ι₁ ≫ c = base _ ≫ self q := by
  have := isFullInclusion_bscNerveι.mono
  obtain ⟨K, hK⟩ := isFullInclusion_bscNerveι.exists_lift (homotopy (q ≫ bscNerveι)) fun
      ⟨x, e⟩ => by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective e
    fin_cases i
    · exact ⟨_, (ConcreteCategory.congr_hom (congr_app (ι₀_homotopy (q ≫ bscNerveι)) _) x).symm⟩
    · exact ⟨_, (ConcreteCategory.congr_hom (congr_app (ι₁_homotopy (q ≫ bscNerveι)) _) x).symm⟩
  let M : (basicsOver (q ≫ bscNerveι) ⊗ Δ[1]) ⊗ Δ[1] ⟶ basicsOver (q ≫ bscNerveι) ⊗ Δ[1] :=
    lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ altSliceOver.intervalJoin)
  have hM₀ : ι₀ ≫ M = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by ext d x; rfl) ?_
    ext d ⟨x, e⟩
    exact SSet.stdSimplex.ext _ _ fun _ => max_eq_left (Fin.zero_le _)
  have hM₁ : ι₁ ≫ M = fst _ _ ≫ ι₁ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by ext d x; rfl) ?_
    ext d ⟨x, e⟩
    exact SSet.stdSimplex.ext _ _ fun _ => max_eq_right (Fin.le_last _)
  have hM₀' : ι₀ ▷ Δ[1] ≫ M = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by ext d x; rfl) ?_
    ext d ⟨x, e⟩
    exact SSet.stdSimplex.ext _ _ fun _ => max_eq_right (Fin.zero_le _)
  have hM₁' : ι₁ ▷ Δ[1] ≫ M = fst _ _ ≫ ι₁ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by ext d x; rfl) ?_
    ext d ⟨x, e⟩
    exact SSet.stdSimplex.ext _ _ fun _ => max_eq_left (Fin.le_last _)
  have h₀ : ι₀ ≫ M ≫ homotopy _ = K ≫ bscNerveι := by rw [reassoc_of% hM₀, hK]
  have h₁ : ι₁ ≫ M ≫ homotopy _ = (fst _ _ ≫ base _) ≫ q ≫ bscNerveι := by
    rw [reassoc_of% hM₁, ι₁_homotopy, Category.assoc]
  refine ⟨K, pack _ K (fst _ _ ≫ base _) (M ≫ homotopy _) h₀ h₁, hK,
    pack_toBsc (σ := q ≫ bscNerveι) _ _ _ _ _, hom_ext ?_ ?_ ?_, hom_ext ?_ ?_ ?_⟩
  · rw [Category.assoc, pack_toBsc, ← cancel_mono bscNerveι, Category.assoc, hK, ι₀_homotopy,
      Category.id_comp]
  · rw [Category.assoc, pack_base, ι₀_fst_assoc, Category.id_comp]
  · rw [comp_whiskerRight_assoc, whiskerRight_pack_homotopy, reassoc_of% hM₀',
      MonoidalCategory.id_whiskerRight, Category.id_comp]
  · rw [Category.assoc, pack_toBsc, ← cancel_mono bscNerveι, Category.assoc, hK, ι₁_homotopy,
      Category.assoc, Category.assoc, reassoc_of% self_toBsc q]
  · rw [Category.assoc, pack_base, ι₁_fst_assoc, Category.assoc, self_base, Category.comp_id]
  · rw [comp_whiskerRight_assoc, whiskerRight_pack_homotopy, reassoc_of% hM₁', ι₁_homotopy,
      comp_whiskerRight_assoc, whiskerRight_self_homotopy, whiskerRight_fst_assoc]

end basicsOver

open basicsOver

/-- Maps to `Mfld(B)` over the same singular manifolds whose values on the basics over them are
homotopic are homotopic. -/
theorem exists_homotopy_of_basicValue {φ : A ⟶ snglrNerve} {v w : A ⟶ mfld B}
    (hv : v ≫ forget B = φ) (hw : w ≫ forget B = φ) (H : basicsOver φ ⊗ Δ[1] ⟶ B.carrier)
    (hH : H ≫ B.toBsc = fst _ _ ≫ toBsc φ) (h₀ : ι₀ ≫ H = comap v hv ≫ basicValue B)
    (h₁ : ι₁ ≫ H = comap w hw ≫ basicValue B) :
    ∃ G : A ⊗ Δ[1] ⟶ mfld B, ι₀ ≫ G = v ∧ ι₁ ≫ G = w ∧ G ≫ forget B = fst _ _ ≫ φ := by
  let s : basicsOver (fst A Δ[1] ≫ φ) ⟶ basicsOver φ ⊗ Δ[1] :=
    lift (comap (fst _ _) rfl) (base _ ≫ snd _ _)
  have hs : (s ≫ H) ≫ B.toBsc = toBsc _ := by
    rw [Category.assoc, hH, lift_fst_assoc]
    rfl
  let G := ofBasicValue _ (s ≫ H) hs
  have hG : G ≫ forget B = fst _ _ ≫ φ := ofBasicValue_forget _ _ hs
  have hGv : comap G hG ≫ basicValue B = s ≫ H := comap_ofBasicValue _ _ hs
  have key : ∀ {i : A ⟶ A ⊗ Δ[1]} {j : basicsOver φ ⟶ basicsOver φ ⊗ Δ[1]} {u : A ⟶ mfld B}
      (hu : u ≫ forget B = φ), i ≫ fst _ _ = 𝟙 A → j ≫ fst _ _ = 𝟙 _ →
      base φ ≫ i ≫ snd _ _ = j ≫ snd _ _ → j ≫ H = comap u hu ≫ basicValue B → i ≫ G = u := by
    intro i j u hu hi hj hij h
    have hi' : i ≫ fst _ _ ≫ φ = φ := by rw [reassoc_of% hi]
    refine hom_ext_basicValue ((Category.assoc _ _ _).trans ((congrArg _ hG).trans hi')) hu ?_
    have e : comap i hi' ≫ s = j := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst, hj]
        refine hom_ext rfl ?_ rfl
        rw [Category.assoc, comap_base, ← Category.assoc, comap_base, Category.assoc, hi,
          Category.comp_id, Category.id_comp]
      · rw [Category.assoc, lift_snd, ← Category.assoc, comap_base, Category.assoc, hij]
    exact (congrArg (comap i hi' ≫ ·) hGv).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ H) e).trans h))
  exact ⟨G, key hv (ι₀_fst _) (ι₀_fst _) rfl h₀, key hw (ι₁_fst _) (ι₁_fst _) rfl h₁, hG⟩

/-- The value of a structure on basics at these basics themselves. -/
def selfValue {q : A ⟶ bscNerve} (w : A ⟶ mfld B) (hw : w ≫ forget B = q ≫ bscNerveι) :
    A ⟶ B.carrier :=
  self q ≫ comap w hw ≫ basicValue B

section SelfValue

variable {q : A ⟶ bscNerve}

/-- The value lies over the basics. -/
theorem selfValue_toBsc {w : A ⟶ mfld B} (hw : w ≫ forget B = q ≫ bscNerveι) :
    selfValue w hw ≫ B.toBsc = q := by
  rw [selfValue, Category.assoc, Category.assoc, basicValue_toBsc]
  exact self_toBsc q

/-- Every object of `B` over a basic is the value of a structure on this basic. -/
theorem exists_selfValue_eq {a : A ⟶ B.carrier} (ha : a ≫ B.toBsc = q) :
    ∃ (w : A ⟶ mfld B) (hw : w ≫ forget B = q ≫ bscNerveι), selfValue w hw = a := by
  have := isFullInclusion_bscNerveι.mono
  obtain ⟨K, c, hK, hc, hc₀, hc₁⟩ := exists_contraction q
  have hself : Mono (self q) := ⟨fun f g h => by
    simpa only [Category.assoc, self_base, Category.comp_id] using congrArg (· ≫ base _) h⟩
  have hK₀ : ι₀ ≫ K = toBsc _ := by
    rw [← cancel_mono bscNerveι, Category.assoc, hK, ι₀_homotopy]
  obtain ⟨L, hL, hLs, -⟩ := exists_homotopy_lift B.isRightFibration (self q) K (fst _ _ ≫ a)
    (base _ ≫ a)
    (by rw [← cancel_mono bscNerveι, Category.assoc, Category.assoc, Category.assoc, hK,
      whiskerRight_self_homotopy, reassoc_of% ha])
    (by rw [← hc, reassoc_of% hc₁, self_toBsc, Category.assoc, ha])
    (by rw [ι₁_fst_assoc, reassoc_of% self_base q])
  have h : (ι₀ ≫ L) ≫ B.toBsc = toBsc (q ≫ bscNerveι) := by rw [Category.assoc, hL, hK₀]
  refine ⟨ofBasicValue _ (ι₀ ≫ L) h, ofBasicValue_forget _ _ h, ?_⟩
  rw [selfValue, comap_ofBasicValue, ← ι₀_comp_assoc, hLs, ι₀_fst_assoc]

/-- Structures on basics with the same value at these basics are homotopic. -/
theorem exists_homotopy_of_selfValue_eq {v w : A ⟶ mfld B} (hv : v ≫ forget B = q ≫ bscNerveι)
    (hw : w ≫ forget B = q ≫ bscNerveι) (h : selfValue v hv = selfValue w hw) :
    ∃ G : A ⊗ Δ[1] ⟶ mfld B, ι₀ ≫ G = v ∧ ι₁ ≫ G = w ∧
      G ≫ forget B = fst _ _ ≫ q ≫ bscNerveι := by
  have := isFullInclusion_bscNerveι.mono
  obtain ⟨K, c, hK, hc, hc₀, hc₁⟩ := exists_contraction q
  have hK₀ : ι₀ ≫ K = toBsc _ := by
    rw [← cancel_mono bscNerveι, Category.assoc, hK, ι₀_homotopy]
  have hB := IsRightFibration.liftsHomotopiesFromOne B.isRightFibration
  have hl : ∀ {u : A ⟶ mfld B} (hu : u ≫ forget B = q ≫ bscNerveι),
      (c ≫ comap u hu ≫ basicValue B) ≫ B.toBsc = K := fun hu => by
    rw [Category.assoc, Category.assoc, basicValue_toBsc]
    exact hc
  obtain ⟨H, h₀, h₁, hH⟩ := hB.exists_start_homotopy (hl hv) (hl hw) (by
    rw [reassoc_of% hc₁, reassoc_of% hc₁]
    exact congrArg (base _ ≫ ·) h)
  refine exists_homotopy_of_basicValue hv hw H (by rw [hH, hK₀]) ?_ ?_
  · rw [h₀, reassoc_of% hc₀]
  · rw [h₁, reassoc_of% hc₀]

/-- The value at the basics themselves is natural. -/
theorem comp_selfValue {A' : SSet.{1}} {w : A ⟶ mfld B} (f : A' ⟶ A)
    (hw : w ≫ forget B = q ≫ bscNerveι) {q' : A' ⟶ bscNerve}
    (hf : (f ≫ w) ≫ forget B = q' ≫ bscNerveι) (hq : f ≫ q = q') :
    f ≫ selfValue w hw = selfValue (f ≫ w) hf := by
  subst hq
  have h : self (f ≫ q) ≫ comap f (Category.assoc _ _ _).symm = f ≫ self q := by
    refine hom_ext ?_ ?_ ?_
    · refine (self_toBsc (f ≫ q)).trans ?_
      rw [Category.assoc, self_toBsc]
    · rw [Category.assoc, comap_base, ← Category.assoc, self_base, Category.assoc, self_base,
        Category.id_comp, Category.comp_id]
    · rw [comp_whiskerRight_assoc, whiskerRight_comap_homotopy, whiskerRight_self_homotopy,
        comp_whiskerRight_assoc, whiskerRight_self_homotopy, whiskerRight_fst_assoc,
        Category.assoc]
  rw [selfValue, ← Category.assoc, ← h, Category.assoc]
  rfl

end SelfValue

/-- A map to `Mfld(B)` over the basics is one to the manifolds on basics. -/
theorem exists_lift_isBasic {q : A ⟶ bscNerve} {w : A ⟶ mfld B}
    (hw : w ≫ forget B = q ≫ bscNerveι) :
    ∃ g : A ⟶ (InfinityCat.fullSubcomplex (mfld B) (IsBasic B) : SSet.{1}),
      g ≫ Subcomplex.ι _ = w := by
  refine ⟨Subcomplex.lift w (range_le_fullSubcomplex _ fun x => ?_), Subcomplex.lift_ι _ _⟩
  have h : (forget B).app _ (w.app _ x) = bscNerveι.app _ (q.app _ x) :=
    ConcreteCategory.congr_hom (congr_app hw _) x
  change (snglrNerve.space ((forget B).app _ (w.app _ x))).IsBasic
  rw [h]
  exact ((q.app _ x).obj ⟨⟨0⟩⟩).2

/-- A homotopy over the base of a right fibration is invertible. -/
theorem isInvertibleTransformation_of_isRightFibration {X S : SSet.{1}} [Quasicategory X]
    {p : X ⟶ S} (hp : InfinityCat.IsRightFibration p) {h : A ⊗ Δ[1] ⟶ X} {u : A ⟶ S}
    (hu : h ≫ p = fst _ _ ≫ u) : IsInvertibleTransformation h := by
  intro k
  rw [isInvertibleEdge_iff_edge]
  obtain ⟨I⟩ := hp.invStruct_of_degenerate
    (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h))) (t := u.app _ k) (by
      change p.app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h)) = _
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hu, lift_fst_assoc, const_comp,
        yonedaEquiv_const_edge])
  exact ⟨I⟩

/-- **The `B`-manifolds on basics are the objects of `B`.**  The full subcategory of `Mfld(B)` on
the manifolds whose space is a basic is equivalent to `B` over the basics, by the functor `r` that
takes such a manifold to the value of its structure on the whole manifold. -/
theorem exists_isEquivalenceOver_isBasic (B : CategoryOfBasics) :
    ∃ (q : (InfinityCat.fullSubcomplex (mfld B) (IsBasic B) : SSet.{1}) ⟶ bscNerve)
      (r : (InfinityCat.fullSubcomplex (mfld B) (IsBasic B) : SSet.{1}) ⟶ B.carrier),
      Subcomplex.ι _ ≫ forget B = q ≫ bscNerveι ∧ IsEquivalenceOver q B.toBsc r ∧
        ∀ (M : (InfinityCat.fullSubcomplex (mfld B) (IsBasic B) : SSet.{1}) _⦋0⦌)
          (s : (basicsOver M.1.1) _⦋0⦌), s.1.2 = (𝟙 _, fst _ _ ≫ M.1.1) →
            r.app _ M = M.1.2.1.app _ s := by
  have := isFullInclusion_bscNerveι.mono
  let E : (mfld B).Subcomplex := InfinityCat.fullSubcomplex (mfld B) (IsBasic B)
  let q : (E : SSet.{1}) ⟶ bscNerve := liftBsc (E.ι ≫ forget B) fun x =>
    (vertex_mem_fullSubcomplex_iff (P := IsBasic B) x.1).1 x.2
  have hq : E.ι ≫ forget B = q ≫ bscNerveι := rfl
  have hE : IsPullback E.ι q (forget B) bscNerveι := by
    refine IsPullback.mk' hq (fun _ f g h _ => (cancel_mono E.ι).1 h) fun K w t h => ?_
    obtain ⟨g, hg⟩ := exists_lift_isBasic h
    exact ⟨g, hg, by rw [← cancel_mono bscNerveι, Category.assoc, ← hq, reassoc_of% hg, h]⟩
  have hqr : LiftsHomotopiesFromOne q := (IsRightFibration.liftsHomotopiesFromOne
    (forget_isRightFibration B)).of_isPullback hE
  let r := selfValue E.ι hq
  have hr : r ≫ B.toBsc = q := selfValue_toBsc hq
  obtain ⟨w, hw, hwr⟩ := exists_selfValue_eq (B := B) (a := 𝟙 B.carrier) (Category.id_comp _)
  obtain ⟨g, hg⟩ := exists_lift_isBasic hw
  have hgq : g ≫ q = B.toBsc := by
    rw [← cancel_mono bscNerveι, Category.assoc, ← hq, reassoc_of% hg, hw]
  have hgr : g ≫ r = 𝟙 _ := by
    rw [← hwr]
    exact (comp_selfValue g hq (by rw [hg, hw]) hgq).trans (by congr 1)
  have hrw : (r ≫ w) ≫ forget B = q ≫ bscNerveι := by rw [Category.assoc, hw, reassoc_of% hr]
  obtain ⟨G, hG₀, hG₁, hG⟩ := exists_homotopy_of_selfValue_eq hq hrw (by
    rw [← comp_selfValue r hw hrw hr, hwr, Category.comp_id])
  obtain ⟨H, hH⟩ := exists_lift_isBasic (q := fst _ _ ≫ q) (w := G) (by rw [hG, Category.assoc])
  have hHq : H ≫ q = fst _ _ ≫ q := by
    rw [← cancel_mono bscNerveι, Category.assoc, ← hq, reassoc_of% hH, hG, Category.assoc]
  have := hqr.quasicategory
  have := hqr.isRightFibration.innerFibration
  have := B.isRightFibration.innerFibration
  refine ⟨q, r, hq, ⟨hr, g, hgq, areNaturallyEquivalentOver_of_transformation H ?_ ?_ hHq
    (isInvertibleTransformation_of_isRightFibration hqr.isRightFibration hHq), ?_⟩,
    fun M s hs => ?_⟩
  · rw [← cancel_mono E.ι, Category.assoc, hH, hG₀, Category.id_comp]
  · rw [← cancel_mono E.ι, Category.assoc, hH, hG₁, Category.assoc, hg]
  · rw [hgr]
    exact AreNaturallyEquivalentOver.refl _ _
  · let m : Δ[0] ⟶ (E : SSet.{1}) := (SSet.yonedaEquiv (n := ⦋0⦌)).symm M
    have hm : SSet.yonedaEquiv (m ≫ E.ι) = M.1 := (SSet.yonedaEquiv_comp _ _).trans
      (congrArg (E.ι.app _) (Equiv.apply_symm_apply (SSet.yonedaEquiv (n := ⦋0⦌)) M))
    have hM : M.1.1 = m ≫ q ≫ bscNerveι := by
      rw [← hm, yonedaEquiv_fst, Category.assoc, hq]
    refine comap_basicValue_app hq M s ((self q).app _ M) (Prod.ext ?_ ?_)
    · rw [← cancel_mono bscNerveι, ← s.2.1, hs, hM, ι₀_fst_assoc]
      exact Category.assoc _ _ _
    · rw [hs, hM]
      refine Prod.ext ?_ ?_
      · change m ≫ 𝟙 _ = 𝟙 _ ≫ m
        rw [Category.comp_id, Category.id_comp]
      · change m ▷ Δ[1] ≫ fst _ _ ≫ q ≫ bscNerveι = fst _ _ ≫ m ≫ q ≫ bscNerveι
        rw [whiskerRight_fst_assoc]

end BManifold
