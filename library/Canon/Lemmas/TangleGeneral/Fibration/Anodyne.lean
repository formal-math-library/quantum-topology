import Canon.Lemmas.CobordismLow.Equivariant.FibreLift
import Canon.Lemmas.TangleGeneral.Fibration.Horn

/-!
# A monomorphism that is a weak homotopy equivalence is anodyne

The fibred families in a cofree simplicial set, over the standard simplices, form a simplicial set
with a tautological family over it. The tautological family is fibred, and by the extension of
families along horns their simplicial set is a Kan complex. Every Kan fibration is a base change
of a tautological family, so a monomorphism that is a weak homotopy equivalence, which lifts
against fibrations over Kan complexes, lifts against every Kan fibration.

## Main results

* `TangleGeneral.exists_isPullback_kanComplex`
* `TangleGeneral.anodyneExtensions_of_isWeakEquivalence`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
  Opposite Limits

open scoped SSet.modelCategoryQuillen

namespace TangleGeneral

variable (κ₀ : Type u)

/-- The simplicial set of fibred families in the cofree simplicial set on sequences in `κ₀`. -/
def families : SSet.{u} where
  obj n := {F : ((SSet.stdSimplex.{u}.obj n.unop) ⊗ cofree (ℕ → κ₀)).Subcomplex //
    Fibration (F.ι ≫ fst (SSet.stdSimplex.{u}.obj n.unop) (cofree (ℕ → κ₀)))}
  map θ := ↾fun F => ⟨F.1.preimage (SSet.stdSimplex.{u}.map θ.unop ▷ cofree (ℕ → κ₀)),
    have := F.2; fibration_preimage _ _⟩
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun F => Subtype.ext ?_
    change F.1.preimage (SSet.stdSimplex.{u}.map (𝟙 n.unop) ▷ _) = F.1
    rw [show SSet.stdSimplex.{u}.map (𝟙 n.unop) = 𝟙 _ from SSet.stdSimplex.{u}.map_id _,
      preimage_id_whiskerRight]
  map_comp θ τ := by
    refine ConcreteCategory.hom_ext _ _ fun F => Subtype.ext ?_
    change F.1.preimage (SSet.stdSimplex.{u}.map (τ.unop ≫ θ.unop) ▷ _) = _
    rw [show SSet.stdSimplex.{u}.map (τ.unop ≫ θ.unop) = SSet.stdSimplex.{u}.map τ.unop ≫
      SSet.stdSimplex.{u}.map θ.unop from SSet.stdSimplex.{u}.map_comp _ _,
      preimage_comp_whiskerRight]
    rfl

/-- The tautological family over the simplicial set of fibred families. -/
def totalFamily : (families κ₀ ⊗ cofree (ℕ → κ₀)).Subcomplex where
  obj n := {z | ((SSet.stdSimplex.objEquiv.{u}.symm (𝟙 n.unop), z.2) :
    (SSet.stdSimplex.{u}.obj n.unop ⊗ cofree (ℕ → κ₀)).obj n) ∈ z.1.1.obj n}
  map θ z hz := z.1.1.map θ hz

variable {κ₀}

/-- The tautological family restricts to a family on the simplex classifying it. -/
theorem preimage_totalFamily_yonedaEquiv_symm {n : SimplexCategory}
    (F : (families κ₀).obj (op n)) :
    (totalFamily κ₀).preimage (SSet.yonedaEquiv.symm F ▷ cofree (ℕ → κ₀)) = F.1 := by
  ext m ⟨s, v⟩
  obtain ⟨φ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective s
  change ((SSet.stdSimplex.objEquiv.symm (𝟙 m.unop), v) :
      (SSet.stdSimplex.{u}.obj m.unop ⊗ cofree (ℕ → κ₀)).obj m) ∈
    ((SSet.yonedaEquiv.symm F).app m (SSet.stdSimplex.objEquiv.symm φ)).1.obj m ↔ _
  rw [SSet.yonedaEquiv_symm_app_objEquiv_symm]
  change ((SSet.stdSimplex.objEquiv.symm (𝟙 m.unop ≫ φ), v) :
    (SSet.stdSimplex.{u}.obj n ⊗ cofree (ℕ → κ₀)).obj m) ∈ F.1.obj m ↔ _
  rw [Category.id_comp]
  rfl

/-- A map into the simplicial set of fibred families is determined by the base change of the
tautological family along it. -/
theorem hom_ext_of_preimage_totalFamily {B : SSet.{u}} {χ χ' : B ⟶ families κ₀}
    (h : (totalFamily κ₀).preimage (χ ▷ cofree (ℕ → κ₀)) =
      (totalFamily κ₀).preimage (χ' ▷ cofree (ℕ → κ₀))) : χ = χ' := by
  ext ⟨n⟩ x
  have hc : ∀ ψ : B ⟶ families κ₀,
      ((totalFamily κ₀).preimage (ψ ▷ cofree (ℕ → κ₀))).preimage
        (SSet.yonedaEquiv.symm x ▷ cofree (ℕ → κ₀)) = (ψ.app (op n) x).1 := fun ψ => by
    rw [← preimage_comp_whiskerRight, SSet.yonedaEquiv_symm_comp]
    exact preimage_totalFamily_yonedaEquiv_symm _
  exact Subtype.ext ((hc χ).symm.trans ((congrArg (fun G : (B ⊗ cofree (ℕ → κ₀)).Subcomplex =>
    G.preimage (SSet.yonedaEquiv.symm x ▷ cofree (ℕ → κ₀))) h).trans (hc χ')))

/-- **Every fibred family is a base change of the tautological one.** -/
theorem exists_classifyingMap {B : SSet.{u}} (F : (B ⊗ cofree (ℕ → κ₀)).Subcomplex)
    [Fibration (F.ι ≫ fst B (cofree (ℕ → κ₀)))] :
    ∃ χ : B ⟶ families κ₀, (totalFamily κ₀).preimage (χ ▷ cofree (ℕ → κ₀)) = F := by
  let χ : B ⟶ families κ₀ :=
    { app := fun n => ↾fun x =>
        ⟨F.preimage (SSet.yonedaEquiv.symm x ▷ cofree (ℕ → κ₀)), fibration_preimage _ _⟩
      naturality := fun n n' θ => by
        ext x
        refine Subtype.ext ?_
        change F.preimage _ = (F.preimage _).preimage _
        rw [← preimage_comp_whiskerRight, SSet.yonedaEquiv_symm_naturality_left]
        rfl }
  refine ⟨χ, ?_⟩
  ext n ⟨x, v⟩
  change ((SSet.yonedaEquiv (X := B).symm x).app n (SSet.stdSimplex.objEquiv.symm (𝟙 n.unop)), v)
    ∈ F.obj n ↔ _
  rw [SSet.yonedaEquiv_symm_app_objEquiv_symm, op_id, Functor.map_id_apply]
  rfl

/-- The tautological family is fibred. -/
theorem fibration_totalFamily :
    Fibration ((totalFamily κ₀).ι ≫ fst (families κ₀) (cofree (ℕ → κ₀))) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ j hj
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  refine ⟨fun {top σ} sq => ?_⟩
  let T := totalFamily κ₀
  let P := T.preimage (σ ▷ cofree (ℕ → κ₀))
  have hP : Fibration (P.ι ≫ fst _ _) := by
    have hF := preimage_totalFamily_yonedaEquiv_symm (SSet.yonedaEquiv σ)
    rw [Equiv.symm_apply_apply] at hF
    have := (SSet.yonedaEquiv σ).2
    rw [show P = _ from hF]
    infer_instance
  have := (SSet.modelCategoryQuillen.fibration_iff _).1 hP _
    (SSet.modelCategoryQuillen.horn_ι_mem_J (n + 1) i)
  have ht : SSet.Subcomplex.range (lift Λ[n + 1, i].ι (top ≫ T.ι ≫ snd _ _)) ≤ P := by
    rintro m _ ⟨z, rfl⟩
    change ((lift Λ[n + 1, i].ι (top ≫ T.ι ≫ snd _ _)) ≫ σ ▷ cofree (ℕ → κ₀)).app m z ∈ T.obj m
    rw [show lift Λ[n + 1, i].ι (top ≫ T.ι ≫ snd _ _) ≫ σ ▷ cofree (ℕ → κ₀) = top ≫ T.ι by
      ext1
      · simp only [Category.assoc, whiskerRight_fst, lift_fst_assoc]
        exact sq.w.symm
      · simp]
    exact (top.app m z).2
  have sq' : CommSq (SSet.Subcomplex.lift _ ht) Λ[n + 1, i].ι (P.ι ≫ fst _ _) (𝟙 _) :=
    ⟨by rw [SSet.Subcomplex.lift_ι_assoc, lift_fst, Category.comp_id]⟩
  have hl : SSet.Subcomplex.range (sq'.lift ≫ P.ι ≫ σ ▷ cofree (ℕ → κ₀)) ≤ T := by
    rintro m _ ⟨z, rfl⟩
    exact (sq'.lift.app m z).2
  refine CommSq.HasLift.mk' ⟨SSet.Subcomplex.lift _ hl, ?_, ?_⟩
  · rw [← cancel_mono T.ι, Category.assoc, SSet.Subcomplex.lift_ι, sq'.fac_left_assoc,
      SSet.Subcomplex.lift_ι_assoc]
    ext1
    · simp only [Category.assoc, whiskerRight_fst, lift_fst_assoc]
      exact sq.w.symm
    · simp
  · rw [SSet.Subcomplex.lift_ι_assoc, Category.assoc, Category.assoc, whiskerRight_fst,
      ← Category.assoc, ← Category.assoc, Category.assoc sq'.lift, sq'.fac_right,
      Category.id_comp]

/-- **The simplicial set of fibred families is a Kan complex.** -/
theorem kanComplex_families [Nonempty κ₀] : SSet.KanComplex (families κ₀) := by
  refine (isFibrant_iff _).2 ((SSet.modelCategoryQuillen.fibration_iff _).2 ?_)
  intro _ _ j hj
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  refine ⟨fun {c _} _ => ?_⟩
  have := fibration_totalFamily (κ₀ := κ₀)
  have := fibration_preimage (totalFamily κ₀) c
  obtain ⟨F, hF, hF'⟩ :=
    exists_fibration_preimage_horn i ((totalFamily κ₀).preimage (c ▷ cofree (ℕ → κ₀)))
  refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv.symm (⟨F, hF⟩ : (families κ₀).obj (op ⦋n + 1⦌)),
    hom_ext_of_preimage_totalFamily ?_, terminal.hom_ext _ _⟩
  rw [preimage_comp_whiskerRight]
  exact (congrArg
    (fun G : ((Δ[n + 1] : SSet.{u}) ⊗ cofree (ℕ → κ₀)).Subcomplex =>
      G.preimage (Λ[n + 1, i].ι ▷ cofree (ℕ → κ₀)))
    (preimage_totalFamily_yonedaEquiv_symm _)).trans hF'

/-- **Every Kan fibration is a base change of a Kan fibration between Kan complexes.** -/
theorem exists_isPullback_kanComplex {Y B : SSet.{u}} (p : Y ⟶ B) [Fibration p] :
    ∃ (E U : SSet.{u}) (π : E ⟶ U) (g : Y ⟶ E) (χ : B ⟶ U),
      SSet.KanComplex U ∧ Fibration π ∧ IsPullback g p π χ := by
  let κ₀ : Type u := Option (Σ m : SimplexCategory, Y.obj (op m))
  let e : Y ⟶ cofree (ℕ → κ₀) := cofreeLift fun m y _ => some ⟨m, y⟩
  have : Mono e := by
    have h : ∀ n, Mono (e.app n) := fun ⟨m⟩ => (mono_iff_injective _).2 fun y y' hy => by
      have := congrFun (congrFun (congrFun hy m) (𝟙 m)) 0
      rw [cofreeLift_app_id, cofreeLift_app_id] at this
      exact eq_of_heq (Sigma.mk.inj (Option.some.inj this)).2
    exact NatTrans.mono_of_mono_app _
  have : Mono (lift p e) := mono_of_mono_fac (lift_snd p e)
  let F := SSet.Subcomplex.range (lift p e)
  have hF : F.ι ≫ fst B _ = inv (SSet.Subcomplex.toRange (lift p e)) ≫ p := by
    rw [IsIso.eq_inv_comp, SSet.Subcomplex.toRange_ι_assoc, lift_fst]
  have : Fibration (F.ι ≫ fst B (cofree (ℕ → κ₀))) := by
    rw [hF]
    infer_instance
  obtain ⟨χ, hχ⟩ := exists_classifyingMap F
  let T := totalFamily κ₀
  have hg : SSet.Subcomplex.range (lift p e ≫ χ ▷ cofree (ℕ → κ₀)) ≤ T := by
    rintro n _ ⟨y, rfl⟩
    exact hχ.ge n ⟨y, rfl⟩
  refine ⟨T, families κ₀, T.ι ≫ fst _ _, SSet.Subcomplex.lift _ hg, χ, kanComplex_families,
    fibration_totalFamily, ⟨⟨?_⟩, ⟨PullbackCone.isLimitAux' _ fun s => ?_⟩⟩⟩
  · rw [SSet.Subcomplex.lift_ι_assoc, Category.assoc, whiskerRight_fst, lift_fst_assoc]
  have hs : SSet.Subcomplex.range (lift s.snd (s.fst ≫ T.ι ≫ snd _ _)) ≤ F := by
    rintro n _ ⟨z, rfl⟩
    refine hχ.le n ?_
    change (lift s.snd (s.fst ≫ T.ι ≫ snd _ _) ≫ χ ▷ cofree (ℕ → κ₀)).app n z ∈ T.obj n
    rw [show lift s.snd (s.fst ≫ T.ι ≫ snd _ _) ≫ χ ▷ cofree (ℕ → κ₀) = s.fst ≫ T.ι by
      ext1
      · simp [s.condition]
      · simp]
    exact (s.fst.app n z).2
  let l : s.pt ⟶ Y :=
    SSet.Subcomplex.lift _ hs ≫ inv (SSet.Subcomplex.toRange (lift p e))
  have hl : l ≫ lift p e = lift s.snd (s.fst ≫ T.ι ≫ snd _ _) := by
    rw [← SSet.Subcomplex.toRange_ι (lift p e)]
    simp only [l, Category.assoc, IsIso.inv_hom_id_assoc]
    exact SSet.Subcomplex.lift_ι _ _
  refine ⟨l, ?_, ?_, fun {m} hm₁ hm₂ => ?_⟩
  · rw [← cancel_mono T.ι]
    change (l ≫ SSet.Subcomplex.lift _ hg) ≫ T.ι = _
    rw [Category.assoc, SSet.Subcomplex.lift_ι, reassoc_of% hl]
    ext1
    · simp [s.condition]
    · simp
  · have := congrArg (· ≫ fst B _) hl
    simp only [Category.assoc, lift_fst] at this
    exact this
  · change s.pt ⟶ Y at m
    change m ≫ SSet.Subcomplex.lift _ hg = s.fst at hm₁
    change m ≫ p = s.snd at hm₂
    change m = l
    rw [← cancel_mono (lift p e), hl]
    ext1
    · simpa using hm₂
    · rw [Category.assoc, lift_snd, lift_snd, ← hm₁]
      rw [Category.assoc, SSet.Subcomplex.lift_ι_assoc, Category.assoc, whiskerRight_snd, lift_snd]

/-- A vertex of a space of lifts gives a lift. -/
theorem exists_lift_of_liftSpace_vertex {K K' E U : SSet.{u}} (v : K' ⟶ K) [Mono v]
    (hv : HigherCat.IsWeakEquivalence v) (π : E ⟶ U) [Fibration π] [SSet.KanComplex U]
    (g : K ⟶ U) (f : K' ⟶ E) (h : f ≫ π = v ≫ g) :
    ∃ l : K ⟶ E, v ≫ l = f ∧ l ≫ π = g := by
  let a : (CobordismLow.liftSpace π (v ≫ g) : SSet.{u}) _⦋0⦌ :=
    ⟨CobordismLow.homVertex f, fun c _ x => app_congr h c x⟩
  have := CobordismLow.hasLiftingProperty_liftSpace_precomp v π hv (f := g) rfl
    (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
  have sq : CommSq (SSet.Subcomplex.isInitialBot.to _) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
      (CobordismLow.liftSpace.precomp v π (f := g) rfl) (SSet.yonedaEquiv.symm a) :=
    ⟨Subsingleton.elim _ _⟩
  let b : ((ihom K).obj E) _⦋0⦌ := (SSet.yonedaEquiv sq.lift).1
  let l : K ⟶ E :=
    { app := fun c => b.app c (SimplexCategory.const c.unop ⦋0⦌ 0).op
      naturality := fun c c' θ => by
        have := b.naturality θ (SimplexCategory.const c.unop ⦋0⦌ 0).op
        change K.map θ ≫ b.app c' ((SimplexCategory.const c.unop ⦋0⦌ 0).op ≫ θ) = _ at this
        rwa [show (SimplexCategory.const c.unop ⦋0⦌ 0).op ≫ θ =
          (SimplexCategory.const c'.unop ⦋0⦌ 0).op from Quiver.Hom.unop_inj
            (SimplexCategory.isTerminalZero.hom_ext _ _)] at this }
  have hb : (CobordismLow.liftSpace.precomp v π (f := g) rfl).app _ (SSet.yonedaEquiv sq.lift)
      = a := by
    rw [← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]
  refine ⟨l, ?_, ?_⟩
  · ext c x
    exact congrArg (fun z : (CobordismLow.liftSpace π (v ≫ g) : SSet.{u}) _⦋0⦌ =>
      z.1.app c (SimplexCategory.const c.unop ⦋0⦌ 0).op x) hb
  · ext c x
    exact (SSet.yonedaEquiv sq.lift).2 c _ x

/-- **A monomorphism that is a weak homotopy equivalence is anodyne.** -/
theorem anodyneExtensions_of_isWeakEquivalence {A B : SSet.{u}} {i : A ⟶ B} [Mono i]
    (hi : HigherCat.IsWeakEquivalence i) : SSet.anodyneExtensions i := by
  intro Y C p hp
  have : Fibration p := ⟨hp⟩
  refine ⟨fun {f b} sq => ?_⟩
  obtain ⟨E, U, π, g, χ, hU, hπ, hpb⟩ := exists_isPullback_kanComplex p
  obtain ⟨l, hl, hl'⟩ := exists_lift_of_liftSpace_vertex i hi π (b ≫ χ) (f ≫ g) (by
    rw [Category.assoc, hpb.w, reassoc_of% sq.w])
  refine CommSq.HasLift.mk' ⟨hpb.lift l b hl', ?_, hpb.lift_snd _ _ _⟩
  apply hpb.hom_ext
  · rw [Category.assoc, hpb.lift_fst, hl]
  · rw [Category.assoc, hpb.lift_snd, sq.w]

end TangleGeneral
