import Canon.DerivedGeometry.Atlas
import Canon.DerivedGeometry.BaseChange
import Canon.DerivedGeometry.FibreProductMap
import Canon.DerivedGeometry.PointPrestack
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Diagonal
import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductMaps
import Canon.Lemmas.DerivedGeometry.PerfectExamples.ZeroStack
import Canon.Lemmas.DerivedGeometry.PerfectStacks.DualisableSheaves
import Canon.Lemmas.DerivedGeometry.PiZeroZero
import Canon.Lemmas.InfinityCat.ContractibleCompactlyGenerated
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial

/-!
# A perfect morphism and a morphism that is not perfect

The empty stack, whose points are the algebras with zero components, maps perfectly to the point:
its fibre over an affine has contractible spaces of points over zero algebras, so affine diagonal
and a contractible category of sheaves.  A morphism with two lifts of one affine point that have
no common upper bound is not perfect, as the diagonal of its fibre is not affine.

## Main results

* `StatementNotions.isPerfectStack_of_forall_subsingleton`: perfect stacks over zero algebras.
* `StatementNotions.isPerfectMorphism_toPoint_zeroLocus`: the example.
* `StatementNotions.not_isPerfectMorphism_of_lifts`: the criterion for non-examples.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace StatementNotions

open HomInitial in
/-- Over vertices that are strongly final the slice under any vertex is a trivial fibration. -/
theorem trivialFibrations_pullback_snd_forget {C Z : SSet.{u}} (a : C _⦋0⦌) (q : Z ⟶ C)
    (hq : ∀ z : Z _⦋0⦌, IsStronglyFinal (q.app _ z)) :
    trivialFibrations
      (Limits.pullback.snd (altSlice.forget (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C)) q) := by
  rw [trivialFibrations, rlp_monomorphisms]
  rintro A₀ B₀ _ ⟨m⟩
  refine ⟨fun {c d} sq => ?_⟩
  obtain ⟨G, v, hG₀, hG₁, hGv⟩ :=
    altSlice.exists_lift_eq (c ≫ Limits.pullback.fst _ q)
  have hGv' := (congrArg (· ≫ altSlice.forget _) hGv).symm.trans (altSlice.lift_forget' ..)
  have hv : v = ∂Δ[m].ι ≫ d ≫ q := by
    rw [← Category.assoc, ← sq.w, Category.assoc, ← Limits.pullback.condition, ← Category.assoc]
    exact hGv'.symm
  obtain ⟨f, hf₀, hf₁, hfG⟩ := exists_glue_ends (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex)
    (cylinderSlice _ ≫ G) (SSet.const a) (d ≫ q)
    (by rw [endMap_zero_cylinderSlice_comp hG₀, lift_fst_assoc, comp_const, comp_const])
    (by rw [endMap_one_cylinderSlice_comp hG₁, lift_snd_assoc, Category.id_comp, hv])
  have hA : ∀ b : (Δ[1] ⊗ Δ[m] : SSet.{u}) _⦋0⦌,
      b ∈ ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd
        (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex)).obj (op ⦋0⦌) := fun b =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (by simp [boundary_obj_eq_univ]))
  obtain ⟨l, hl, -⟩ := IsFinalOver.exists_extension (π := toUnit C)
    ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex))
    hA f (toUnit _) (CartesianMonoidalCategory.toUnit_unique _ _) (fun n b hb hbA => by
      intro j σ τ _ hσ
      have h₁ : ((Δ[1] ⊗ Δ[m] : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op b).1 = endSimplex _ 1 := by
        have hb₁ : b.1 ∉ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj _ := fun h =>
          hbA ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h))
        obtain ⟨i, hi⟩ := not_not.1 hb₁ 1
        exact SSet.stdSimplex.ext _ _ fun o => le_antisymm (Fin.le_last _)
          (hi ▸ (stdSimplex.asOrderHom b.1).monotone (Fin.le_last i))
      obtain ⟨τ', hτ'⟩ := hq (d.app _ ((Δ[1] ⊗ Δ[m] : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op b).2) j σ
        (hσ.trans (hf₁ _ _ h₁))
      exact ⟨τ', hτ', CartesianMonoidalCategory.toUnit_unique _ _⟩)
  have hl₀ : endMap 0 _ ≫ l = SSet.const a := by
    ext e y
    have h := congrArg (fun φ => φ.app e ⟨(endSimplex e 0, y),
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (endSimplex_mem_boundary e 0))⟩) hl
    exact h.trans (hf₀ _ _ rfl)
  have hl₁ : endMap 1 _ ≫ l = d ≫ q := by
    ext e y
    have h := congrArg (fun φ => φ.app e ⟨(endSimplex e 1, y),
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (endSimplex_mem_boundary e 1))⟩) hl
    exact h.trans (hf₁ _ _ rfl)
  have hlG : Δ[1] ◁ ∂Δ[m].ι ≫ l = cylinderSlice _ ≫ G := by
    ext e y
    have h := congrArg (fun φ => φ.app e ⟨(y.1, y.2.1),
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl y.2.2)⟩) hl
    exact h.trans (hfG _ _ y.2.2)
  let T := altSlice.lift (p := (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C)) (sliceCylinder _ ≫ l)
    (d ≫ q) (by
      ext e ⟨o, y⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hl₀ e) y) (by
      ext e ⟨o, y⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hl₁ e) y)
  refine ⟨⟨⟨Limits.pullback.lift T d (altSlice.lift_forget' ..), Limits.pullback.hom_ext ?_ ?_,
    Limits.pullback.lift_snd _ _ _⟩⟩⟩
  · rw [Category.assoc, Limits.pullback.lift_fst, ← hGv, altSlice.comp_lift]
    congr 1
    · rw [← cylinderSlice_cancel G, ← hlG]
      rfl
    · exact hv.symm
  · rw [Category.assoc, Limits.pullback.lift_snd, sq.w]

/-- A left fibration that is a trivial fibration to a monomorphism has affine diagonal. -/
theorem hasAffineDiagonal_of_trivialFibrations {B Y Z : SSet.{u}} [Quasicategory B]
    {t : Y ⟶ Z} (ι : Z ⟶ B) [Mono ι] (hι : leftFibrations ι) (ht : trivialFibrations t) :
    HasAffineDiagonal (t ≫ ι) := by
  have htl := leftFibrations_of_trivialFibrations ht
  have hq : leftFibrations (t ≫ ι) :=
    MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ htl hι
  have := quasicategory_of_leftFibrations hι
  have := quasicategory_of_leftFibrations hq
  have h₁ : trivialFibrations (Limits.pullback.fst t t) :=
    trivialFibrations_of_isPullback (IsPullback.of_hasPullback t t).flip ht
  have : Quasicategory (Limits.pullback t t) := quasicategory_of_trivialFibrations h₁
  have := quasicategory_of_leftFibrations (leftFibrations_diagonalObj hι)
  exact (hasAffineDiagonal_iff hq).2 (isAffineMorphism_diagonal_comp htl hι
    (isAffineMorphism_of_section h₁ (Limits.pullback.diagonal_fst t))
    (isAffineMorphism_of_trivialFibrations (MorphismProperty.rlp_of_isIso _ _)))

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The quasi-coherent sheaves on a prestack whose points lie over algebras with zero components
form a contractible infinity-category. -/
theorem trivialFibrations_toUnit_qcoh_of_forall_subsingleton (Y : Prestack k)
    (hY : ∀ a : Y.points _⦋0⦌,
      Subsingleton ((animatedAlgebras.piZeroChain (Y.proj.app _ a)).obj (0 : Fin 1))) :
    trivialFibrations (toUnit (Prestack.QCoh Y : SSet.{u + 1})) := by
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFibration_moduleFamilyProj (k := k)
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  obtain ⟨Ψ, -⟩ := Prestack.exists_qcohIso hM Y
  let P : (DGAlgebra k) _⦋0⦌ → Prop := fun s =>
    Subsingleton ((animatedAlgebras.piZeroChain ((toAnimated k).app _ s)).obj (0 : Fin 1))
  have hproj : trivialFibrations (coCartesianSectionsProj (moduleOneProj k)
      (fst _ (Δ[0] : SSet.{u + 1}) ≫ Prestack.dgPoints.algebra Y)) := by
    refine hq.trivialFibrations_sectionsProj_of_contractible (P := P)
      (fun e h => subsingleton_piZero_of_edge (e.map (toAnimated k)) h) (fun s hs => ?_) _
      fun v => ?_
    · obtain ⟨S, rfl⟩ := CoherentNerve.exists_eq_vertexOf s
      obtain ⟨y, hy, hd⟩ := exists_d_eq_one (R := S) hs
      have := MorphismProperty.comp_mem (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
        (moduleFibreIso _).hom _
        (MorphismProperty.rlp_of_isIso _ _) (trivialFibrations_toUnit_moduleCategory hy hd)
      rwa [CartesianMonoidalCategory.comp_toUnit] at this
    · obtain ⟨⟨⟨a, b⟩, hab⟩, w⟩ := v
      show Subsingleton ((animatedAlgebras.piZeroChain ((toAnimated k).app _ b)).obj (0 : Fin 1))
      rw [← show Y.proj.app _ a = (toAnimated k).app _ b from hab]
      exact hY a
  have : IsIso (toUnit (Δ[0] : SSet.{u + 1})) :=
    ⟨⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _,
      CartesianMonoidalCategory.toUnit_unique _ _⟩⟩
  have h := MorphismProperty.comp_mem (MorphismProperty.monomorphisms SSet.{u + 1}).rlp Ψ.inv _
    (MorphismProperty.rlp_of_isIso _ _)
    (MorphismProperty.comp_mem (MorphismProperty.monomorphisms SSet.{u + 1}).rlp _ _ hproj
      (MorphismProperty.rlp_of_isIso _ (toUnit (Δ[0] : SSet.{u + 1}))))
  rwa [CartesianMonoidalCategory.comp_toUnit, CartesianMonoidalCategory.comp_toUnit] at h

/-- **Prestacks over zero algebras.**  A prestack with affine diagonal whose points all lie over
algebras with zero components is a perfect stack. -/
theorem isPerfectStack_of_forall_subsingleton (Y : Prestack k) (hd : HasAffineDiagonal Y.proj)
    (hY : ∀ a : Y.points _⦋0⦌,
      Subsingleton ((animatedAlgebras.piZeroChain (Y.proj.app _ a)).obj (0 : Fin 1))) :
    IsPerfectStack Y := by
  have h := trivialFibrations_toUnit_qcoh_of_forall_subsingleton Y hY
  have := quasicategory_dgAlgebra k
  obtain ⟨x⟩ : Nonempty ((QCoh Y : SSet.{u + 1}) _⦋0⦌) := by
    have : Mono (∂Δ[0] : (Δ[0] : SSet.{u + 1}).Subcomplex).ι := inferInstance
    obtain ⟨l, -⟩ := ((trivialFibrations_toUnit_iff_boundary _).1 h) 0
      (show (∂Δ[0] : SSet.{u + 1}) ⟶ (QCoh Y : SSet.{u + 1}) from
        { app := fun d => ↾fun z => absurd z.2 (by simp [boundary_zero])
          naturality := fun d d' φ => by ext z; exact absurd z.2 (by simp [boundary_zero]) })
    exact ⟨yonedaEquiv l⟩
  have hdu : ∀ z, InfinityCat.IsDualisable (qcohProj Y) z := fun z =>
    isDualisable_of_contractible ⟨_, qcohProj Y,
      isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Y⟩ h z
  exact ⟨hd, isCompactlyGenerated_of_contractible h x,
    fun z => iff_of_true (isCardinalCompact_of_contractible h le_rfl z) (hdu z),
    fun z => iff_of_true (hdu z) (isPerfectObject_of_isDualisable Y (hdu z))⟩

/-- **The empty stack maps perfectly to the point.** -/
theorem isPerfectMorphism_toPoint_zeroLocus : FurtherTheory.IsPerfectMorphism
    (toPoint (⟨zeroLocus k, leftFibrations_zeroLocus k⟩ : Prestack k)) := by
  intro A u
  let Z : Prestack k := ⟨zeroLocus k, leftFibrations_zeroLocus k⟩
  let F := Prestack.fibreProduct u (toPoint Z)
  have := animatedAlgebras.quasicategory k
  have : IsIso (Limits.pullback.fst (point k).obj.hom (point k).obj.hom) :=
    inferInstanceAs (IsIso (Limits.pullback.fst (𝟙 (animatedAlgebras k : SSet.{u + 1})) (𝟙 _)))
  have he : trivialFibrations (VerticalPath.ends (point k).obj.hom) := by
    rw [← Category.comp_id (VerticalPath.ends (point k).obj.hom),
      ← IsIso.hom_inv_id (Limits.pullback.fst (point k).obj.hom (point k).obj.hom),
      ← Category.assoc, VerticalPath.ends_fst]
    exact MorphismProperty.comp_mem (MorphismProperty.monomorphisms SSet.{u + 1}).rlp _ _
      (point k).property.rlp_monomorphisms_source (MorphismProperty.rlp_of_isIso _ _)
  have ht : trivialFibrations (Hom.points (fibreProduct.snd u (toPoint Z))) :=
    MorphismProperty.comp_mem (MorphismProperty.monomorphisms SSet.{u + 1}).rlp _ _
      (trivialFibrations_of_isPullback (IsPullback.of_hasPullback (imagesOfPair u.hom
        (toPoint Z).hom) (VerticalPath.ends (point k).obj.hom)).flip he)
      (trivialFibrations_pullback_snd_forget A (zeroLocus k).hom fun z =>
        isStronglyFinal_of_subsingleton_piZero (vertex_mem_fullSubcomplex_iff_pred _ _ |>.1 z.2))
  have hw : Hom.points (fibreProduct.snd u (toPoint Z)) ≫ (zeroLocus k).hom = F.proj :=
    Hom.points_proj _
  refine isPerfectStack_of_forall_subsingleton F ?_ fun a => ?_
  · rw [← hw]
    exact hasAffineDiagonal_of_trivialFibrations _ (leftFibrations_zeroLocus k) ht
  · exact subsingleton_piZero_of_hom (fibreProduct.snd u (toPoint Z)).hom a

/-- The edge of a point of a fibre product with an affine point runs from that point to
the image. -/
theorem pointFibreProduct_edge_ends {X Y : SSet.{u}} {f : X ⟶ Y} {y : Y _⦋0⦌}
    (p : (pointFibreProduct f y : SSet.{u}) _⦋0⦌) :
    Y.δ 1 (pointFibreProduct.edge p) = y ∧ Y.δ 0 (pointFibreProduct.edge p) = f.app _ p.1.1 :=
  let e := slicePointEdge p.1.2
  ⟨e.src_eq, e.tgt_eq.trans p.2.symm⟩

/-- **A criterion for non-examples.**  A map with two lifts of an affine point of the target
which have no edges to a common point is not a perfect morphism. -/
theorem not_isPerfectMorphism_of_lifts {X Y : Prestack k} {f : X ⟶ Y}
    {A : (animatedAlgebras k) _⦋0⦌} {u : Spec A ⟶ Y} (s t : Spec A ⟶ X) (hs : s ≫ f = u)
    (ht : t ≫ f = u)
    (h : ∀ z : X.points _⦋0⦌,
      ¬(Nonempty (Edge ((Hom.points s).app _ (Spec.identityPoint A)) z) ∧
        Nonempty (Edge ((Hom.points t).app _ (Spec.identityPoint A)) z))) :
    ¬ FurtherTheory.IsPerfectMorphism f := fun hf => by
  let lift' (r : Spec A ⟶ X) (hr : r ≫ f = u) : Spec A ⟶ Prestack.fibreProduct u f :=
    fibreProduct.lift (𝟙 _) r ((Category.id_comp u).trans hr.symm)
  let p (r : Spec A ⟶ X) (hr : r ≫ f = u) : (Prestack.fibreProduct u f).points _⦋0⦌ :=
    (Hom.points (lift' r hr)).app _ (Spec.identityPoint A)
  have hproj : ∀ r hr, (Prestack.fibreProduct u f).proj.app _ (p r hr) =
      (Spec A).proj.app _ (Spec.identityPoint A) := fun r hr =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj (lift' r hr)) _) _
  have hsnd : ∀ r hr, (Hom.points (fibreProduct.snd u f)).app _ (p r hr) =
      (Hom.points r).app _ (Spec.identityPoint A) := fun r hr =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Hom.points
      (fibreProduct.lift_snd (f := u) (g := f) (𝟙 (Spec A)) r _)) _) _
  obtain ⟨c, -⟩ := (hf A u).1
    ⟨(p s hs, p t ht), (hproj s hs).trans (hproj t ht).symm⟩
  let q := Hom.points (fibreProduct.snd u f)
  obtain ⟨e₀, e₁⟩ := pointFibreProduct_edge_ends c
  refine h (q.app _ c.1.1) ⟨⟨?_⟩, ⟨?_⟩⟩
  · exact (Edge.mk (pointFibreProduct.edge c).1.1 (congrArg (fun w ↦ w.1.1) e₀)
      (congrArg (fun w ↦ w.1.1) e₁)).map q |>.ofEq (hsnd s hs) rfl
  · exact (Edge.mk (pointFibreProduct.edge c).1.2 (congrArg (fun w ↦ w.1.2) e₀)
      (congrArg (fun w ↦ w.1.2) e₁)).map q |>.ofEq (hsnd t ht) rfl

end StatementNotions
