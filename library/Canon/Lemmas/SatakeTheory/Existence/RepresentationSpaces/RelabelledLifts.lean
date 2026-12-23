import Canon.Lemmas.LanglandsSpectral.HK.Family.RepresentationLifts

/-!
# Representations move along relabellings of their tuples

The spaces on which representations live depend only on the labels that a tuple reaches, so a point
of one of these spaces moves along a homotopy of tuples that relabels, over constant algebras: from
the end of the homotopy, relative to a part where it is constant.

## Main results

* `SatakeTheory.exists_lift_of_isTupleRelabelling`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement LanglandsSpectral SSet
  SSet.ArrowRetraction

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {C : SSet.{u + 1}}

/-- **Representations move along relabellings of their tuples**, from the end of a homotopy,
relative to a part where it is constant and over constant algebras. -/
theorem exists_lift_of_isTupleRelabelling (W : Prestack k) {τ : C ⊗ Δ[1] ⟶ (operationTuples X).left}
    {γ : C ⟶ (operationTuples X).left} (hτ₁ : ι₁ ≫ τ = γ)
    (hτ : τ ≫ (operationTuples X).hom ≫ snd _ _ =
      fst _ _ ≫ γ ≫ (operationTuples X).hom ≫ snd _ _)
    (hφ : ∀ v : (C ⊗ Δ[1] : SSet.{u + 1}) _⦋0⦌, ∃ φ : nerveEquiv ((τ ≫ tupleChains X).app _ v) ⟶
      nerveEquiv (((fst C Δ[1] ≫ γ) ≫ tupleChains X).app _ v), IsTupleRelabelling φ)
    (A : C.Subcomplex) (hτA : A.ι ▷ Δ[1] ≫ τ = fst _ _ ≫ A.ι ≫ γ)
    (w : C ⟶ (representationPoints X W).left) (hw : w ≫ (representationPoints X W).hom = γ) :
    ∃ l : C ⊗ Δ[1] ⟶ (representationPoints X W).left, l ≫ (representationPoints X W).hom = τ ∧
      ι₁ ≫ l = w ∧ A.ι ▷ Δ[1] ≫ l = fst _ _ ≫ A.ι ≫ w := by
  let K' : (C ⊗ Δ[1]).Subcomplex :=
    A.unionProd (Subcomplex.ofSimplex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
  have hK' : K'.ι ≫ τ = (K'.ι ≫ fst _ _) ≫ γ := by
    ext d ⟨x, hx⟩
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hx with h | h
    · refine (congrArg (fun z => τ.app d z) (eq_ι₁_of_mem x h)).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hτ₁ d) x.1
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hτA d)
        ((⟨x.1, h⟩, x.2) : ((A : SSet.{u + 1}) ⊗ Δ[1]).obj d)
  -- the relabelled triples and the homotopy
  obtain ⟨G, hG₁, hG₂, hG₃⟩ := exists_transfer τ γ (fst C Δ[1])
    hτ.symm hφ
  obtain ⟨R, hR₁, hR₂, hR₃⟩ := exists_transfer γ γ (𝟙 C) (Category.id_comp _) fun v =>
    ⟨eqToHom (by rw [Category.id_comp]), .of_eqToHom _⟩
  rw [Category.comp_id] at hR₁
  rw [Category.id_comp] at hR₂
  obtain ⟨Φ, hΦ₀, hΦ₁, hΦ⟩ := exists_transfer_homotopy γ R hR₁ hR₂ hR₃
  let N := (operationIncidence X).hom
  let j : Triples (K'.ι ≫ τ) ⟶ Triples τ := arrowTriplesMap K'.ι rfl N
  let π : Triples (K'.ι ≫ τ) ⟶ Triples γ := arrowTriplesMap (K'.ι ≫ fst _ _) hK'.symm N
  have hjG : j ≫ G = π ≫ R := by
    have hp : (j ≫ G) ≫ triplePoint γ N = (π ≫ R) ≫ triplePoint γ N := by
      simp only [Category.assoc]
      rw [hG₁, hR₁, ← Category.assoc, arrowTriplesMap_point, arrowTriplesMap_point, Category.assoc]
    refine triples_hom_ext hp (tupleArrow_ext ?_ ?_) ?_
    · rw [Category.assoc, Category.assoc (π ≫ R), ← triplePoint_comp, ← Category.assoc (j ≫ G),
        hp, Category.assoc]
    · rw [Category.assoc, toHomotopy_comp, Category.assoc π, toHomotopy_comp π, Category.assoc,
        Category.assoc, hG₂, hR₂]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc (j ▷ Δ[1]), Category.assoc (π ▷ Δ[1]), lift_fst, lift_fst,
          whiskerRight_fst_assoc,
          whiskerRight_fst_assoc]
        have e : j ≫ triplePoint τ N ≫ fst C Δ[1] ≫ γ = π ≫ triplePoint γ N ≫ γ :=
          (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (arrowTriplesMap_point _ _ _)).trans
            ((Category.assoc _ _ _).trans (((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
              ((Category.assoc _ _ _).symm.trans
                (congrArg (· ≫ γ) (arrowTriplesMap_point _ _ _).symm))).trans
                (Category.assoc _ _ _))))
        rw [← Category.assoc j, e, Category.assoc π]
      · simp only [Category.assoc, lift_snd, tripleAlgebras]
        rw [← Category.assoc (j ▷ Δ[1]), ← toHomotopy_comp, ← Category.assoc (π ▷ Δ[1]),
          ← toHomotopy_comp, arrowTriplesMap_arrow, arrowTriplesMap_arrow]
    · rw [Category.assoc, hG₃, Category.assoc, hR₃]
      exact ((Category.assoc j _ _).symm.trans
        (congrArg (· ≫ incidencePoints X) (arrowTriplesMap_end _ _ _))).trans
        ((Category.assoc π _ _).symm.trans
          (congrArg (· ≫ incidencePoints X) (arrowTriplesMap_end _ _ _))).symm
  -- maps to the prestack
  let Tγ : Over (operationTuples X).left := Over.mk γ
  let f₁ : Triples γ ⟶ _ :=
    mappingFibration.adjunctMap (T := Tγ) (N := operationIncidence X)
      (W := (Over.pullback (operationTuples.toAlgebras X)).obj W.obj) (Over.homMk w hw)
  let F : Triples γ ⟶ W.points := f₁ ≫ pullback.fst _ _
  have hf₁ : f₁ ≫ pullback.snd W.obj.hom (operationTuples.toAlgebras X) =
      tripleEnd γ N ≫ N :=
    mappingFibration.adjunctMap_hom (T := Tγ) _
  have hF : F ≫ W.proj = tripleEnd γ N ≫ N ≫ operationTuples.toAlgebras X := by
    rw [Category.assoc, pullback.condition, reassoc_of% hf₁]
  have hGalg : G ≫ tripleEnd γ N ≫ N ≫ operationTuples.toAlgebras X =
      tripleEnd τ N ≫ N ≫ operationTuples.toAlgebras X := by
    rw [← Category.assoc (tripleEnd γ N), tripleEnd_hom, ← Category.assoc (tripleEnd τ N),
      tripleEnd_hom]
    simp only [operationTuples.toAlgebras, Category.assoc]
    rw [← ι₁_comp_assoc, ← Category.assoc (G ▷ Δ[1]), ← toHomotopy_comp, reassoc_of% hG₂,
      lift_snd]
  have hjalg : j ≫ tripleEnd τ N ≫ N = tripleEnd (K'.ι ≫ τ) N ≫ N := by
    rw [← Category.assoc, arrowTriplesMap_end]
  have hπalg : π ≫ tripleEnd γ N ≫ N = tripleEnd (K'.ι ≫ τ) N ≫ N := by
    rw [← Category.assoc, arrowTriplesMap_end]
  have : Mono j := mono_arrowTriplesMap K'.ι rfl N
  obtain ⟨L, hLq, hLj, hL₀⟩ := SSet.leftFibrations.exists_homotopy_lift W.property j
    (fst _ _ ≫ tripleEnd τ N ≫ N ≫ operationTuples.toAlgebras X) (π ▷ Δ[1] ≫ Φ ≫ F) (G ≫ F)
    (by
      rw [Category.assoc, Category.assoc]
      refine (congrArg (fun z => π ▷ Δ[1] ≫ Φ ≫ z) hF).trans ?_
      refine (congrArg (π ▷ Δ[1] ≫ ·) hΦ).trans ?_
      rw [whiskerRight_fst_assoc, whiskerRight_fst_assoc, reassoc_of% hπalg, reassoc_of% hjalg]
    )
    (by
      rw [ι₀_fst_assoc, Category.assoc]
      exact (congrArg (G ≫ ·) hF).trans hGalg)
    (by rw [← Category.assoc, hjG, ι₀_comp_assoc, reassoc_of% hΦ₀, Category.assoc])
  have hLe : j ≫ ι₁ ≫ L = π ≫ F := by
    rw [← ι₁_comp_assoc, hLj, ι₁_comp_assoc, reassoc_of% hΦ₁]
  let Tτ : Over (operationTuples X).left := Over.mk τ
  let g : (arrowsOut (operationIncidence X)).obj Tτ ⟶
      (Over.pullback (operationTuples.toAlgebras X)).obj W.obj :=
    Over.homMk (pullback.lift (ι₁ ≫ L) (tripleEnd τ N ≫ N) (by
      refine (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hLq).trans ?_)
      rw [ι₁_fst_assoc, Category.assoc]))
      (pullback.lift_snd _ _ _)
  let lo := mappingFibration.ofAdjunct g
  let k₁ : Over.mk (K'.ι ≫ τ) ⟶ Tτ := Over.homMk K'.ι rfl
  let k₂ : Over.mk (K'.ι ≫ τ) ⟶ Tγ := Over.homMk (K'.ι ≫ fst _ _) hK'.symm
  have hl : k₁ ≫ lo = k₂ ≫ Over.homMk (U := Tγ)
      (V := mappingFibration (operationIncidence X)
        ((Over.pullback (operationTuples.toAlgebras X)).obj W.obj)) w hw := by
    refine mappingFibration.hom_ext_adjunctMap ?_
    rw [mappingFibration.adjunctMap_comp, mappingFibration.adjunctMap_comp,
      mappingFibration.adjunctMap_ofAdjunct]
    change j ≫ pullback.lift (ι₁ ≫ L) (tripleEnd τ N ≫ N) _ = π ≫ f₁
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hLe, Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, hjalg, Category.assoc, hf₁, hπalg]
  have hl' : K'.ι ≫ lo.left = (K'.ι ≫ fst _ _) ≫ w := congrArg CommaMorphism.left hl
  have hlτ : lo.left ≫ (representationPoints X W).hom = τ := Over.w lo
  refine ⟨lo.left, hlτ, ?_, ?_⟩
  · let i : C ⟶ (K' : SSet.{u + 1}) := Subcomplex.lift ι₁ (by
      rintro d _ ⟨x, rfl⟩
      exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
        ((Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨_, rfl⟩)))
    have hi : i ≫ K'.ι = ι₁ := Subcomplex.lift_ι _ _
    exact (congrArg (· ≫ lo.left) hi.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (i ≫ ·) hl').trans ((Category.assoc i _ w).symm.trans ((congrArg (· ≫ w)
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst C Δ[1]) hi).trans (ι₁_fst C)))).trans
          (Category.id_comp w)))))
  · let i : (A : SSet.{u + 1}) ⊗ Δ[1] ⟶ (K' : SSet.{u + 1}) := Subcomplex.lift (A.ι ▷ Δ[1]) (by
      rintro d _ ⟨x, rfl⟩
      exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr x.1.2))
    have hi : i ≫ K'.ι = A.ι ▷ Δ[1] := Subcomplex.lift_ι _ _
    exact (congrArg (· ≫ lo.left) hi.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (i ≫ ·) hl').trans ((Category.assoc i _ w).symm.trans ((congrArg (· ≫ w)
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst C Δ[1]) hi).trans
          (whiskerRight_fst _ _)))).trans (Category.assoc _ _ _)))))

end SatakeTheory

end
