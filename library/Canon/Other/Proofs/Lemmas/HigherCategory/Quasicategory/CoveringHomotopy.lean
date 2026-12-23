import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.BaseChange
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoconeSpaceRestriction
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.RightFibrationContractible
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SquareTriangle

/-!
# Homotopies of cone points lift to cocones

For a diagram `F` in a quasicategory, a homotopy of cone points starting at the cone points of a
family of cocones lifts to a homotopy of cocones, by composing. Hence base change along
`apex F : coconeSpace_o F ⟶ X` preserves right anodyne maps, as it does along every left fibration;
over a Kan complex `apex F` is a Kan fibration.

See more: Lurie, *Higher topos theory*, Proposition 4.1.2.15.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

universe u

namespace SSet

/-- Two consecutive homotopies into a quasicategory are two sides of a triangle. -/
theorem exists_triangle_of_quasicategory {D X : SSet.{u}} [Quasicategory X] (G h : D ⊗ Δ[1] ⟶ X)
    (w : ι₁ ≫ G = ι₀ ≫ h) :
    ∃ T : D ⊗ Δ[2] ⟶ X, D ◁ stdSimplex.δ 2 ≫ T = G ∧ D ◁ stdSimplex.δ 0 ≫ T = h := by
  let f : ∀ (j : Fin 3) (_ : j ≠ 1), (Δ[1] : SSet.{u}) ⟶ (ihom D).obj X :=
    fun j _ ↦ if j = 0 then MonoidalClosed.curry h else MonoidalClosed.curry G
  have hf : horn.IsCompatible f := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 2 := by fin_cases j <;> fin_cases k <;> simp_all
    change stdSimplex.δ (1 : Fin 2) ≫ MonoidalClosed.curry h =
      stdSimplex.δ (0 : Fin 2) ≫ MonoidalClosed.curry G
    rw [Canon.δ_one_curry, Canon.δ_zero_curry, w]
  obtain ⟨φ, hφ⟩ := Quasicategory.hornFilling (n := 2) (i := (1 : Fin 3)) (by decide) (by decide)
    hf.desc
  have hφ' : ∀ j (hj : j ≠ (1 : Fin 3)), stdSimplex.δ j ≫ φ = f j hj := fun j hj ↦ by
    rw [← horn.ι_ι_assoc (1 : Fin 3) j hj, ← hφ, hf.ι_desc]
  refine ⟨MonoidalClosed.uncurry φ, ?_, ?_⟩
  · rw [← MonoidalClosed.uncurry_natural_left]
    exact (congrArg MonoidalClosed.uncurry (hφ' 2 (by decide))).trans
      (MonoidalClosed.uncurry_curry G)
  · rw [← MonoidalClosed.uncurry_natural_left]
    exact (congrArg MonoidalClosed.uncurry (hφ' 0 (by decide))).trans
      (MonoidalClosed.uncurry_curry h)

namespace coconeSpace_o

variable {B X P : SSet.{u}} {F : B ⟶ X}

/-- A homotopy starting at the cone points of a family of cocones lifts to one of cocones. -/
theorem exists_lift_apex [Quasicategory X] (φ : P ⟶ coconeSpace_o F) (h : P ⊗ Δ[1] ⟶ X)
    (h₀ : ι₀ ≫ h = φ ≫ apex F) :
    ∃ Φ : P ⊗ Δ[1] ⟶ coconeSpace_o F, ι₀ ≫ Φ = φ ∧ Φ ≫ apex F = h := by
  obtain ⟨T, hTG, hTh⟩ := exists_triangle_of_quasicategory (cylinderOf φ) (snd B P ▷ Δ[1] ≫ h) (by
    rw [ι₁_cylinderOf, ι₀_comp_assoc, h₀])
  let G : (B ⊗ (P ⊗ Δ[1])) ⊗ Δ[1] ⟶ X :=
    lift (lift (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _ ≫ fst _ _))
      (lift (snd _ _) (fst _ _ ≫ snd _ _ ≫ snd _ _) ≫ squareToTriangle) ≫ T
  refine ⟨ofCylinder h G ?_ ?_, hom_ext_cylinderOf ?_ ?_, ofCylinder_apex _ _ _ _⟩
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨b, p, t⟩ ↦ ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (ι₀_cylinderOf φ) m)
      ((b, p) : (B ⊗ P).obj m))
    rw [← hTG]
    refine congrArg (T.app m) (Prod.ext rfl ?_)
    apply stdSimplex.objEquiv.injective
    ext k
    rfl
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨b, p, t⟩ ↦ ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hTh m)
      (((b, p), t) : ((B ⊗ P) ⊗ Δ[1]).obj m))
    refine congrArg (T.app m) (Prod.ext rfl ?_)
    apply stdSimplex.objEquiv.injective
    ext k
    rfl
  · rw [Category.assoc, ofCylinder_apex, h₀]
  · rw [cylinderOf_comp, cylinderOf_ofCylinder, ← hTG]
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨b, p⟩, e⟩ ↦ ?_
    refine congrArg (T.app m) (Prod.ext rfl ?_)
    apply stdSimplex.objEquiv.injective
    ext k
    change (if stdSimplex.asOrderHom e k = 0 then (0 : Fin 3) else (0 : Fin 2).succ).1 =
      (Fin.succAbove 2 (stdSimplex.asOrderHom e k)).1
    generalize stdSimplex.asOrderHom e k = x
    fin_cases x <;> rfl

/-- Base change along `apex F` carries right anodyne maps to right anodyne maps. -/
theorem rightAnodyne_baseChange_map [Quasicategory X] {C C' : SSet.{u}} {i : C ⟶ C'}
    (hi : rightAnodyne i) {π : C ⟶ X} {π' : C' ⟶ X} (h : i ≫ π' = π) :
    rightAnodyne (baseChange.map (apex F) i h) := by
  refine SSet.rightAnodyne_baseChange_map (fun n j hj σ ↦ ?_) hi h
  refine baseChange.rightAnodyne_map_of_preimage (apex F) Λ[n + 1, j] σ ?_
  let E := baseChange.complex (apex F) σ
  let pr : (E : SSet.{u}) ⟶ Δ[n + 1] := E.ι ≫ fst _ _
  let h' : (E : SSet.{u}) ⊗ Δ[1] ⟶ X := pr ▷ Δ[1] ≫ hornPush j ≫ σ
  obtain ⟨Φ, hΦ₀, hΦ⟩ := exists_lift_apex (F := F) (E.ι ≫ snd _ _) h' (by
    rw [ι₀_comp_assoc, reassoc_of% (ι₀_hornPush.{u} j)]
    exact SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ z.2)
  refine rightAnodyne_of_deformation _
    (Subcomplex.lift (lift (pr ▷ Δ[1] ≫ hornPush j) Φ) (by
      rintro m - ⟨z, rfl⟩
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hΦ m) z).symm)) ?_ ?_
  · rw [← cancel_mono E.ι, Category.assoc]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, Category.id_comp]
      change ι₀ ≫ pr ▷ Δ[1] ≫ hornPush j = pr
      rw [ι₀_comp_assoc, ι₀_hornPush, Category.comp_id]
    · rw [Category.assoc, Category.assoc, Category.id_comp]
      exact hΦ₀
  · rintro m ⟨z, e⟩ hz
    refine horn_unionProd_le_preimage_hornPush hj m
      (a := ((pr.app m z, e) : ((Δ[n + 1] : SSet.{u}) ⊗ Δ[1]).obj m)) ?_
    rcases hz with ⟨-, he⟩ | ⟨hz, -⟩
    exacts [Or.inl ⟨trivial, he⟩, Or.inr ⟨hz, trivial⟩]

/-- The cone point map is a Kan fibration for diagrams in a Kan complex. -/
theorem fibration_apex {T : SSet.{u}} [KanComplex T] (F : B ⟶ T) : Fibration (apex F) := by
  rw [modelCategoryQuillen.fibration_iff]
  intro _ _ j hj
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  refine ⟨fun {φ a} sq ↦ ?_⟩
  let D₀ : (B ⊗ Δ[n + 1]).Subcomplex := (⊥ : B.Subcomplex).unionProd Λ[n + 1, i]
  let r : (D₀ : SSet.{u}) ⟶ B ⊗ (Λ[n + 1, i] : SSet.{u}) :=
    lift (D₀.ι ≫ fst _ _) (Subcomplex.lift (D₀.ι ≫ snd _ _) (by
      rintro m - ⟨z, rfl⟩
      rcases z.2 with ⟨-, h⟩ | ⟨h, -⟩
      exacts [h, h.elim]))
  let k : (D₀ : SSet.{u}) ⊗ Δ[1] ⟶ T := r ▷ Δ[1] ≫ cylinderOf φ
  have w := coconeEnds_compat D₀ F a k (by
    rw [ι₀_comp_assoc, ι₀_cylinderOf, CartesianMonoidalCategory.lift_fst_assoc, Category.assoc])
    (by
      rw [ι₁_comp_assoc, ι₁_cylinderOf, CartesianMonoidalCategory.lift_snd_assoc, sq.w]
      rfl)
  have hC := Subcomplex.unionProd.isPushout D₀ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  let U : ((B ⊗ Δ[n + 1]) ⊗ Δ[1]).Subcomplex := D₀.unionProd ∂Δ[1]
  let f : (U : SSet.{u}) ⟶ T := hC.desc (coconeEnds F a) k w
  have hU : anodyneExtensions U.ι := anodyneExtensions_unionProd_ι' _ _
    (anodyneExtensions_unionProd_ι _ _ (anodyneExtensions.horn_ι i))
  have sq' : CommSq f U.ι (Limits.terminal.from T) (Limits.terminal.from _) :=
    ⟨Limits.terminal.hom_ext _ _⟩
  have := hU (Limits.terminal.from T) (by rw [← HomotopicalAlgebra.fibration_iff]; infer_instance)
  have hG : ∀ m (z : ((B ⊗ Δ[n + 1]) ⊗ Δ[1]).obj m) (hz : z ∈ U.obj m),
      sq'.lift.app m z = f.app m ⟨z, hz⟩ := fun m z hz ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app sq'.fac_left m) ⟨z, hz⟩
  have fe : ∀ m (z : ((B ⊗ Δ[n + 1]) ⊗ Δ[1]).obj m)
      (he : z.2 ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj m),
      sq'.lift.app m z = if stdSimplex.asOrderHom z.2 0 = 0 then F.app m z.1.1
        else a.app m z.1.2 := fun m z he ↦
    (hG m z (Or.inl ⟨trivial, he⟩)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (hC.inl_desc (coconeEnds F a) k w) m)
        ((z.1, ⟨z.2, he⟩) : ((B ⊗ Δ[n + 1]) ⊗ (∂Δ[1] : SSet.{u})).obj m))
  refine ⟨⟨⟨ofCylinder a sq'.lift ?_ ?_, hom_ext_cylinderOf ?_ ?_, ofCylinder_apex _ _ _ _⟩⟩⟩
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun d ↦ ?_
    exact (fe m (ι₀.app m d) ((mem_boundary_one_iff _).2 (Or.inl fun _ ↦ rfl))).trans (if_pos rfl)
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun d ↦ ?_
    exact (fe m (ι₁.app m d) ((mem_boundary_one_iff _).2 (Or.inr fun _ ↦ rfl))).trans
      (if_neg (by decide : (1 : Fin 2) ≠ 0))
  · rw [Category.assoc, ofCylinder_apex, sq.w]
  · rw [cylinderOf_comp, cylinderOf_ofCylinder]
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨b, x⟩, e⟩ ↦ ?_
    have hd : ((b, x.1) : (B ⊗ Δ[n + 1]).obj m) ∈ D₀.obj m := Or.inl ⟨trivial, x.2⟩
    exact (hG m ((b, x.1), e) (Or.inr ⟨hd, trivial⟩)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (hC.inr_desc (coconeEnds F a) k w) m)
        ((⟨_, hd⟩, e) : ((D₀ : SSet.{u}) ⊗ Δ[1]).obj m))

end coconeSpace_o

end SSet
