import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum
import Canon.Lemmas.SSet.FunctorComplexVertex
import Canon.Lemmas.SSet.NerveRightKanExtension
import Canon.Lemmas.SSet.NerveTruncation
import Canon.Lemmas.SSet.NerveZeroVertex

/-!
# Diagrams on the grid in the nerve of a pointed category

For `n : ℤ` let `Q_n` be the points of `ℤ × ℤ` off the diagonal or at level at least `n`. In a
category with a zero object a transformation on `Q_n` to a diagram that vanishes off the diagonal
extends by zero; the extension is unique when the target also vanishes on the diagonal below `n`.
So the right Kan extension from `Q_n` of a prespectrum object in the nerve is obtained by setting
the values on the diagonal below `n` to zero, naturally in the object.

## Main results

* `SSet.GridTruncation.exists_extension`, `existsUnique_extension`.
* `SSet.GridTruncation.isRightKanExtension_of_vanishes`,
  `SSet.GridTruncation.isZeroVertex_of_isRightKanExtension`.
* `SSet.GridTruncation.exists_truncation`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

noncomputable section

namespace SSet.GridTruncation

open NerveTruncation

variable {A : Type u} [SmallCategory A]

/-- The points `(i, j)` outside `Q_n`, diagonal below `n`. -/
def Below (n : ℤ) (p : ℤ × ℤ) : Prop := p.1 = p.2 ∧ p.1 < n

omit [SmallCategory A] in
theorem not_below_iff (n : ℤ) (p : ℤ × ℤ) : ¬ Below n p ↔ p.1 ≠ p.2 ∨ n ≤ p.1 := by
  unfold Below
  omega

/-- The inclusion of `Q_n` in `ℤ × ℤ`. -/
abbrev inclusion (n : ℤ) :
    ULift.{u} {p : ℤ × ℤ // p.1 ≠ p.2 ∨ n ≤ p.1} ⥤ ULift.{u} (ℤ × ℤ) :=
  Monotone.functor (f := fun q ↦ ULift.up q.down.val) fun _ _ h ↦ h

/-- The diagrams that vanish off the diagonal. -/
def VanishesOffDiagonal (F : ULift.{u} (ℤ × ℤ) ⥤ A) : Prop :=
  ∀ p : ℤ × ℤ, p.1 ≠ p.2 → IsZero (F.obj ⟨p⟩)

/-- The diagrams that vanish on the diagonal below `n`: the spectra below `n` of an ordinary
category, where loop objects are zero. -/
def VanishesBelow (n : ℤ) (F : ULift.{u} (ℤ × ℤ) ⥤ A) : Prop :=
  ∀ p : ℤ × ℤ, Below n p → IsZero (F.obj ⟨p⟩)

variable [HasZeroMorphisms A]

/-- A transformation on `Q_n` to a diagram that vanishes off the diagonal extends by zero. -/
theorem exists_extension {F G : ULift.{u} (ℤ × ℤ) ⥤ A} (hG : VanishesOffDiagonal G) (n : ℤ)
    (α : inclusion n ⋙ F ⟶ inclusion n ⋙ G) :
    ∃ β : F ⟶ G, Functor.whiskerLeft (inclusion n) β = α ∧
      ∀ p : ℤ × ℤ, Below n p → β.app ⟨p⟩ = 0 := by
  classical
  let c (x : ULift.{u} (ℤ × ℤ)) : F.obj x ⟶ G.obj x :=
    if h : Below n x.down then 0 else α.app ⟨⟨x.down, (not_below_iff n x.down).1 h⟩⟩
  have hc0 {x : ULift.{u} (ℤ × ℤ)} (h : Below n x.down) : c x = 0 := dif_pos h
  have hc1 {x : ULift.{u} (ℤ × ℤ)} (h : ¬ Below n x.down) :
      c x = α.app ⟨⟨x.down, (not_below_iff n x.down).1 h⟩⟩ := dif_neg h
  have nat : ∀ ⦃x y : ULift.{u} (ℤ × ℤ)⦄ (f : x ⟶ y), F.map f ≫ c y = c x ≫ G.map f := by
    intro x y f
    have hxy : x.down.1 ≤ y.down.1 ∧ x.down.2 ≤ y.down.2 := leOfHom f
    by_cases hp : Below n x.down <;> by_cases hq : Below n y.down
    · rw [hc0 hp, hc0 hq, comp_zero, zero_comp]
    · -- from a point below `n` to one in `Q_n` a transformation factors through a zero object
      rw [hc0 hp, zero_comp]
      by_cases hqd : y.down.1 = y.down.2
      · have hj : n ≤ y.down.1 := by
          rcases (not_below_iff n y.down).1 hq with h | h
          exacts [absurd hqd h, h]
        obtain ⟨hp1, hp2⟩ := hp
        let r : ULift.{u} {p : ℤ × ℤ // p.1 ≠ p.2 ∨ n ≤ p.1} :=
          ⟨⟨(x.down.1, y.down.2), Or.inl (by dsimp only; omega)⟩⟩
        let y' : ULift.{u} {p : ℤ × ℤ // p.1 ≠ p.2 ∨ n ≤ p.1} :=
          ⟨⟨y.down, (not_below_iff n y.down).1 hq⟩⟩
        have hxr : x ≤ ⟨r.down.val⟩ := ⟨le_rfl, hxy.2⟩
        have hry : r ≤ y' := ⟨hxy.1, le_rfl⟩
        have h0 : α.app r = 0 :=
          (hG r.down.val (show x.down.1 ≠ y.down.2 by omega)).eq_of_tgt _ _
        have hn : F.map ((inclusion n).map (homOfLE hry)) ≫ α.app y' = 0 :=
          (α.naturality (homOfLE hry)).trans (by rw [h0, zero_comp])
        rw [hc1 hq, show f = homOfLE hxr ≫ (inclusion n).map (homOfLE hry) from rfl]
        exact ((congrArg (· ≫ α.app y') (F.map_comp _ _)).trans (Category.assoc _ _ _)).trans
          ((congrArg (F.map _ ≫ ·) hn).trans comp_zero)
      · exact (hG y.down hqd).eq_of_tgt _ _
    · rw [hc0 hq, comp_zero]
      by_cases hpd : x.down.1 = x.down.2
      · obtain ⟨hq1, hq2⟩ := hq
        exact absurd ⟨hpd, lt_of_le_of_lt hxy.1 hq2⟩ hp
      · rw [(hG x.down hpd).eq_of_tgt (c x) 0, zero_comp]
    · rw [hc1 hp, hc1 hq]
      exact α.naturality (homOfLE (show (⟨⟨x.down, (not_below_iff n x.down).1 hp⟩⟩ :
        ULift.{u} {p : ℤ × ℤ // p.1 ≠ p.2 ∨ n ≤ p.1}) ≤
          ⟨⟨y.down, (not_below_iff n y.down).1 hq⟩⟩ from hxy))
  refine ⟨⟨c, nat⟩, ?_, fun p hp ↦ dif_pos hp⟩
  ext ⟨⟨p, hp⟩⟩
  exact dif_neg ((not_below_iff n p).2 hp)

/-- To a diagram that vanishes off the diagonal and below `n`, a transformation is the same as a
transformation on `Q_n`. -/
theorem existsUnique_extension {F G : ULift.{u} (ℤ × ℤ) ⥤ A} (hG : VanishesOffDiagonal G)
    {n : ℤ} (hG' : VanishesBelow n G) (α : inclusion n ⋙ F ⟶ inclusion n ⋙ G) :
    ∃! β : F ⟶ G, Functor.whiskerLeft (inclusion n) β = α := by
  obtain ⟨β, hβ, -⟩ := exists_extension hG n α
  refine ⟨β, hβ, fun γ hγ ↦ ?_⟩
  ext ⟨p⟩
  by_cases hp : Below n p
  · exact (hG' p hp).eq_of_tgt _ _
  · exact congrArg (fun δ ↦ δ.app ⟨⟨p, (not_below_iff n p).1 hp⟩⟩) (hγ.trans hβ.symm)

omit [HasZeroMorphisms A] in
/-- The value of a diagram given by a functor. -/
theorem nerveEquiv_nerveMap_app (F : ULift.{u} (ℤ × ℤ) ⥤ A) (p : ℤ × ℤ) :
    nerveEquiv ((nerveMap F).app _ (gridVertex p)) = F.obj ⟨p⟩ :=
  rfl

/-- A diagram in the nerve of `A` that vanishes off the diagonal and below `n` is the right Kan
extension of its restriction to `Q_n`. -/
theorem isRightKanExtension_of_vanishes (G : ULift.{u} (ℤ × ℤ) ⥤ A) (hG : VanishesOffDiagonal G)
    {n : ℤ} (hG' : VanishesBelow n G) :
    IsRightKanExtension (belowInclusion n) (belowInclusion n ≫ nerveMap G) (nerveMap G)
      (snd _ _ ≫ belowInclusion n ≫ nerveMap G) := by
  refine isRightKanExtension_nerve_of_existsUnique _ _ fun Y e h0 h1 ↦ ?_
  obtain ⟨⟨F⟩, rfl⟩ :=
    nerveFunctor.map_surjective (X := Cat.of (ULift.{u} (ℤ × ℤ))) (Y := Cat.of A) Y
  change ULift.{u} (ℤ × ℤ) ⥤ A at F
  obtain ⟨α, rfl⟩ := exists_cylinder_eq e (inclusion n ⋙ F) (inclusion n ⋙ G) h0 h1
  obtain ⟨β, hβ, -⟩ := exists_extension hG n α
  have slice {H : nerve (ULift.{u} (ℤ × ℤ)) ⊗ Δ[1] ⟶ nerve A}
      (hH : belowInclusion n ▷ Δ[1] ≫ H = cylinder α)
      (q : ULift.{u} {p : ℤ × ℤ // p.1 ≠ p.2 ∨ n ≤ p.1}) :
      lift (const (gridVertex q.down.val)) (𝟙 Δ[1]) ≫ H =
        lift (const (nerveEquiv.symm q)) (𝟙 Δ[1]) ≫ cylinder α := by
    rw [← hH, lift_whiskerRight_assoc]
    exact congrArg (fun z ↦ lift z (𝟙 Δ[1]) ≫ H)
      (const_comp (nerveEquiv.symm q : (nerve _) _⦋0⦌) (belowInclusion n)).symm
  have hres : belowInclusion n ▷ Δ[1] ≫ cylinder β = cylinder α :=
    (whiskerRight_cylinder (inclusion n) β).trans (congrArg cylinder hβ)
  refine ⟨cylinder β, ⟨cylinder_zero β, cylinder_one β, hres⟩, fun g ⟨g0, g1, g2⟩ ↦ ?_⟩
  refine sliceSeparated_nerve _ _ (fun v ↦ ?_) fun t ↦ ?_
  · obtain ⟨⟨p⟩, rfl⟩ := nerveEquiv.symm.surjective v
    by_cases hp : Below n p
    · refine hom_ext_edge ?_
      have hsrc (H : nerve (ULift.{u} (ℤ × ℤ)) ⊗ Δ[1] ⟶ nerve A) (i : Fin 2)
          (K : ULift.{u} (ℤ × ℤ) ⥤ A)
          (hH : lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm i)) ≫ H = nerveMap K) :
          (lift (const (gridVertex p)) (𝟙 Δ[1]) ≫ H).app _ (stdSimplex.obj₀Equiv.symm i) =
            (nerveMap K).app _ (gridVertex p) := by
        rw [app_lift_const, ← hH, app_const_lift]
      have left (H : Δ[1] ⟶ nerve A) :
          (nerve A).δ 1 (H.app _ (yonedaEquiv (𝟙 _))) = H.app _ (stdSimplex.obj₀Equiv.symm 0) := by
        rw [← δ_naturality_apply]
        exact congrArg (H.app _) (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)
      have right (H : Δ[1] ⟶ nerve A) :
          (nerve A).δ 0 (H.app _ (yonedaEquiv (𝟙 _))) = H.app _ (stdSimplex.obj₀Equiv.symm 1) := by
        rw [← δ_naturality_apply]
        exact congrArg (H.app _) (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)
      have r (H : nerve (ULift.{u} (ℤ × ℤ)) ⊗ Δ[1] ⟶ nerve A) (i : Fin 2)
          (K : ULift.{u} (ℤ × ℤ) ⥤ A)
          (hH : lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm i)) ≫ H = nerveMap K) :=
        congrArg (fun z ↦ nerveEquiv z) (hsrc H i K hH)
      refine ComposableArrows.ext₁ ?_ ?_ ?_
      · exact ((congrArg (fun z ↦ nerveEquiv z) (left _)).trans (r g 0 F g0)).trans
          ((congrArg (fun z ↦ nerveEquiv z) (left _)).trans (r _ 0 F (cylinder_zero β))).symm
      · exact ((congrArg (fun z ↦ nerveEquiv z) (right _)).trans (r g 1 G g1)).trans
          ((congrArg (fun z ↦ nerveEquiv z) (right _)).trans (r _ 1 G (cylinder_one β))).symm
      · refine IsZero.eq_of_tgt ?_ _ _
        exact (hG' p hp).of_iso
          (eqToIso ((congrArg (fun z ↦ nerveEquiv z) (right _)).trans (r g 1 G g1)))
    · exact (slice g2 ⟨⟨p, (not_below_iff n p).1 hp⟩⟩).trans (slice hres _).symm
  · obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · exact g0.trans (cylinder_zero β).symm
    · exact g1.trans (cylinder_one β).symm

omit [HasZeroMorphisms A] in
/-- The object of a zero vertex of a nerve is a zero object. -/
theorem isZero_of_isZeroVertex {x : (nerve A) _⦋0⦌} (h : IsZeroVertex (nerve A) x) :
    IsZero (nerveEquiv x) := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
  rw [Equiv.apply_symm_apply]
  exact (isZeroVertex_nerve_iff_isZero a).1 h

omit [HasZeroMorphisms A] in
/-- The diagram of a prespectrum object in the nerve of `A` is given by a functor that vanishes
off the diagonal. -/
theorem exists_functor (X : (prespectrumObjects (nerve A) : SSet.{u}) _⦋0⦌) :
    ∃ F : ULift.{u} (ℤ × ℤ) ⥤ A, homOfVertex X.1 = nerveMap F ∧ VanishesOffDiagonal F := by
  obtain ⟨⟨F⟩, hF⟩ := nerveFunctor.map_surjective (X := Cat.of (ULift.{u} (ℤ × ℤ)))
    (Y := Cat.of A) (homOfVertex X.1)
  refine ⟨F, hF.symm, fun p hp ↦ ?_⟩
  have h : IsZeroVertex (nerve A) (gridValue _ X.1 p) :=
    (vertex_mem_fullSubcomplex_iff_pred _ _).1 X.2 p.1 p.2 hp
  have hx : nerveEquiv (gridValue _ X.1 p) = F.obj ⟨p⟩ :=
    congrArg (fun f : nerve (ULift.{u} (ℤ × ℤ)) ⟶ nerve A ↦
      nerveEquiv (f.app _ (gridVertex p))) hF.symm
  exact hx ▸ isZero_of_isZeroVertex h

/-- A right Kan extension from `Q_n` in the nerve of a category with zero morphisms, agreeing
with the extended diagram on `Q_n`, is zero on the diagonal below `n`: loop objects are zero. -/
theorem isZeroVertex_of_isRightKanExtension {n : ℤ}
    (Y : (prespectrumObjects (nerve A) : SSet.{u}) _⦋0⦌)
    (Φ : nerve (ULift.{u} (ℤ × ℤ)) ⟶ nerve A)
    (he : belowInclusion n ≫ homOfVertex Y.1 = belowInclusion n ≫ Φ)
    (hR : IsRightKanExtension (belowInclusion n) (belowInclusion n ≫ Φ) (homOfVertex Y.1)
      (snd _ _ ≫ belowInclusion n ≫ Φ)) {i : ℤ} (hi : i < n) :
    IsZeroVertex (nerve A) (gridValue (nerve A) Y.1 (i, i)) := by
  obtain ⟨G, hG, hG0⟩ := exists_functor Y
  obtain ⟨β, hβ, hβ0⟩ := exists_extension hG0 n (𝟙 (inclusion n ⋙ G))
  rw [← he, hG] at hR
  have hres : belowInclusion n ▷ Δ[1] ≫ cylinder β = fst _ _ ≫ belowInclusion n ≫ nerveMap G :=
    (whiskerRight_cylinder (inclusion n) β).trans ((congrArg cylinder hβ).trans (cylinder_id _))
  have key := eq_const_of_isRightKanExtension_nerve (belowInclusion n) (nerveMap G) hR
    (cylinder β) (cylinder_zero β) (cylinder_one β) hres (gridVertex (i, i))
  have hid : β.app ⟨(i, i)⟩ = 𝟙 _ := by
    have k := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ nerve A ↦ f.app _ (yonedaEquiv (𝟙 _)))
      ((cylinder_slice β ⟨(i, i)⟩).symm.trans key)
    rw [const_app_one] at k
    exact eq_of_heq (congr_arg_heq ComposableArrows.hom
      (((yonedaEquiv_symm_app_id _).symm.trans k).trans
        ((congrArg ((nerve A).σ 0) (nerveMap_app_mk₀ G ⟨(i, i)⟩)).trans
          (nerve.σ_zero_nerveEquiv_symm (G.obj ⟨(i, i)⟩)))))
  have hz : IsZero (G.obj ⟨(i, i)⟩) :=
    (IsZero.iff_id_eq_zero _).2 (hid.symm.trans (hβ0 (i, i) ⟨rfl, hi⟩))
  rw [show gridValue (nerve A) Y.1 (i, i) = (nerveMap G).app _ (gridVertex (i, i)) from
    congrArg (fun f : nerve (ULift.{u} (ℤ × ℤ)) ⟶ nerve A ↦ f.app _ (gridVertex (i, i))) hG,
    ← nerveEquiv.symm_apply_apply ((nerveMap G).app _ (gridVertex (i, i))),
    isZeroVertex_nerve_iff_isZero]
  exact hz

variable [HasZeroObject A]

/-- Setting the values on the diagonal below `n` to zero is natural in the prespectrum object,
changes nothing on `Q_n`, and gives right Kan extensions. -/
theorem exists_truncation (n : ℤ) :
    ∃ L : (prespectrumObjects (nerve A) : SSet.{u}) ⟶ (prespectrumObjects (nerve A) : SSet.{u}),
      L ≫ (prespectrumObjects (nerve A)).ι ≫ (pre (belowInclusion n)).app (nerve A) =
        (prespectrumObjects (nerve A)).ι ≫ (pre (belowInclusion n)).app (nerve A) ∧
      ∀ X, IsRightKanExtension (belowInclusion n) (belowInclusion n ≫ homOfVertex X.1)
        (homOfVertex (L.app _ X).1) (snd _ _ ≫ belowInclusion n ≫ homOfVertex X.1) := by
  let P : SSet.{u} := prespectrumObjects (nerve A)
  let H : nerve (ULift.{u} (ℤ × ℤ)) ⊗ P ⟶ nerve A := uncurry (prespectrumObjects (nerve A)).ι
  let b : (nerve (ULift.{u} (ℤ × ℤ)) ⊗ P) _⦋0⦌ → Prop := fun z ↦ Below n (nerveEquiv z.1).down
  have hval (z : (nerve (ULift.{u} (ℤ × ℤ)) ⊗ P) _⦋0⦌) :
      H.app _ z = (homOfVertex z.2.1).app _ z.1 := by
    refine Eq.trans (app_const_lift H z.1 z.2).symm ?_
    exact congrArg (fun f : nerve (ULift.{u} (ℤ × ℤ)) ⟶ nerve A ↦ f.app _ z.1)
      (homOfVertex_app (prespectrumObjects (nerve A)).ι z.2).symm
  have hoff (z : (nerve (ULift.{u} (ℤ × ℤ)) ⊗ P) _⦋0⦌)
      (hz : (nerveEquiv z.1).down.1 ≠ (nerveEquiv z.1).down.2) :
      IsZero (nerveEquiv (H.app _ z)) := by
    obtain ⟨F, hF, hF0⟩ := exists_functor z.2
    rw [hval, hF]
    exact hF0 _ hz
  have hb : CanTruncate H b := by
    intro e hs ht
    refine hoff _ fun hd ↦ hs ⟨hd, ?_⟩
    have hle : nerveEquiv ((nerve (ULift.{u} (ℤ × ℤ))).δ 1 e.1) ≤
        nerveEquiv ((nerve (ULift.{u} (ℤ × ℤ))).δ 0 e.1) :=
      leOfHom (ComposableArrows.hom e.1)
    exact lt_of_le_of_lt hle.1 ht.2
  have hmem : Subcomplex.range (curry (truncate H b hb)) ≤ prespectrumObjects (nerve A) := by
    rintro m _ ⟨s, rfl⟩ θ
    rw [← NatTrans.naturality_apply]
    intro i j hij
    rw [gridValue, homOfVertex_curry_app, app_const_lift]
    refine (congrArg (IsZeroVertex (nerve A)) ((nerveEquiv.symm_apply_apply _).trans
      (truncate_app_of_not hb (gridVertex (i, j), P.map θ.op s) ?_).symm)).mp
        ((isZeroVertex_nerve_iff_isZero _).2 (hoff (gridVertex (i, j), P.map θ.op s) hij))
    exact fun hc ↦ hij hc.1
  have hagree : belowInclusion n ▷ P ≫ truncate H b hb = belowInclusion n ▷ P ≫ H := by
    have hnot (z : (nerve (ULift.{u} {p : ℤ × ℤ // p.1 ≠ p.2 ∨ n ≤ p.1}) ⊗ P) _⦋0⦌) :
        ¬ b ((belowInclusion n ▷ P).app _ z) :=
      (not_below_iff n _).2 (nerveEquiv z.1).down.2
    exact (comp_truncate hb _ fun e _ ht ↦ absurd ht (hnot _)).trans
      (truncate_eq_self (H := belowInclusion n ▷ P ≫ H) _ hnot)
  let L : P ⟶ P := Subcomplex.lift (curry (truncate H b hb)) hmem
  have hL : L ≫ (prespectrumObjects (nerve A)).ι ≫ (pre (belowInclusion n)).app (nerve A) =
      (prespectrumObjects (nerve A)).ι ≫ (pre (belowInclusion n)).app (nerve A) := by
    rw [← Category.assoc, Subcomplex.lift_ι, ← curry_uncurry (prespectrumObjects (nerve A)).ι,
      curry_pre_app, curry_pre_app]
    exact congrArg curry hagree
  refine ⟨L, hL, fun X ↦ ?_⟩
  have e : belowInclusion n ≫ homOfVertex (L.app _ X).1 = belowInclusion n ≫ homOfVertex X.1 := by
    rw [← homOfVertex_pre_app_vertex, ← homOfVertex_pre_app_vertex]
    exact congrArg homOfVertex (congrArg (fun f : P ⟶ _ ↦ f.app _ X) hL)
  obtain ⟨G, hG, hG0⟩ := exists_functor (L.app _ X)
  rw [← e, hG]
  refine isRightKanExtension_of_vanishes G hG0 fun p hp ↦ ?_
  have hv : (nerveMap G).app _ (gridVertex p) = (truncate H b hb).app _ (gridVertex p, X) := by
    rw [← hG, ← app_const_lift]
    exact congrArg (fun f : nerve (ULift.{u} (ℤ × ℤ)) ⟶ nerve A ↦ f.app _ (gridVertex p))
      (homOfVertex_curry_app (truncate H b hb) X)
  rw [← nerveEquiv_nerveMap_app, hv]
  exact isZero_truncate_app hb _ hp

end SSet.GridTruncation

end
