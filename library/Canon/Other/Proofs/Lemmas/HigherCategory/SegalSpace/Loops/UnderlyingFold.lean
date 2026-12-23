import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Trivial
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Classes
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Product
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.Segal
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.UnderlyingFold.Existence
import Mathlib.CategoryTheory.Products.Unitor

/-!
# Loops of underlying fold Segal spaces

Making a diagram constant above one of the first `k` of `k + 1` directions does not change its
`k`-fold loops: the restrictions of a loop to the vertices in that direction are constant. Hence
the underlying fold Segal space of an injectively fibrant uple Segal space has the same `k`-fold
loops.

## Main results

* `Canon.MultiSimplicialSpace.IsUnderlyingNFold.isLevelwiseWeakEquivalence_loopsMap`
-/

open CategoryTheory Opposite Simplicial Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon

open MultiSimplicialSpace

variable {D : Type} [SmallCategory D] {k : ℕ}

namespace vertexProducts

/-- A map cartesian over the vertices in one of the first directions is an isomorphism on loops in
these directions. -/
theorem IsVertexCartesian.isIso_loopsMap {U X : D × (MultiSimplex (k + 1))ᵒᵖ ⥤ SSet.{u}}
    {η : U ⟶ X} {i : Fin k} (hη : IsVertexCartesian η (Fin.castAdd 1 i)) (d : D)
    (c : MultiSimplicialSpace.Object (Prod.sectR d (MultiSimplex (k + 1))ᵒᵖ ⋙ U)) :
    IsIso (loopsMap (k := k) (n := 1) (Functor.whiskerLeft (Prod.sectR d _) η) c) := by
  let Ud : MultiSimplicialSpace.{u} (k + 1) := Prod.sectR d (MultiSimplex (k + 1))ᵒᵖ ⋙ U
  let Xd : MultiSimplicialSpace.{u} (k + 1) := Prod.sectR d (MultiSimplex (k + 1))ᵒᵖ ⋙ X
  let ηd : Ud ⟶ Xd := Functor.whiskerLeft (Prod.sectR d _) η
  suffices ∀ j, IsIso ((loopsMap (k := k) (n := 1) ηd c).app j) from NatIso.isIso_of_isIso_app _
  intro j
  let p := (MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j.unop
  let x : D × (MultiSimplex (k + 1))ᵒᵖ := (d, op p)
  let LU := loopsSubcomplex (k := k) (n := 1) Ud c j.unop
  let LX := loopsSubcomplex (k := k) (n := 1) Xd (Object.map ηd c) j.unop
  have hv : ∀ a, CollapsesOuter (MultiSimplex.vertex (Fin.castAdd 1 i) p a) := fun a ↦
    ⟨i, a, SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q ↦ by
      rw [MultiSimplex.vertex_self]
      rfl))⟩
  let cU : ∀ {T : SSet.{u}} (q : MultiSimplex (k + 1)), T ⟶ U.obj (d, op q) :=
    fun q ↦ SSet.const (degenerate c q)
  let cX : ∀ {T : SSet.{u}} (q : MultiSimplex (k + 1)), T ⟶ X.obj (d, op q) :=
    fun q ↦ SSet.const (degenerate (Object.map ηd c) q)
  have hη' : ∀ {T : SSet.{u}} (q : MultiSimplex (k + 1)),
      (cU q : T ⟶ _) ≫ η.app (d, op q) = cX q := fun q ↦
    (SSet.const_comp _ _).trans (congrArg SSet.const (map_degenerate ηd c q))
  have hconst : ∀ {T : SSet.{u}} {q q' : MultiSimplex (k + 1)} (f : q' ⟶ q),
      (cU q : T ⟶ _) ≫ U.map (Prod.mkHom (𝟙 d) f.op) = cU q' := fun f ↦
    (SSet.const_comp _ _).trans (congrArg SSet.const (map_degenerate_self c f))
  have hconstX : ∀ {T : SSet.{u}} {q q' : MultiSimplex (k + 1)} (f : q' ⟶ q),
      (cX q : T ⟶ _) ≫ X.map (Prod.mkHom (𝟙 d) f.op) = cX q' := fun f ↦
    (SSet.const_comp _ _).trans (congrArg SSet.const (map_degenerate_self (X := Xd)
        (Object.map ηd c) f))
  let ιX : (LX : SSet.{u}) ⟶ X.obj x := LX.ι
  let ιU : (LU : SSet.{u}) ⟶ U.obj x := LU.ι
  have hιX : ∀ {q : MultiSimplex (k + 1)} (f : q ⟶ p), CollapsesOuter f →
      ιX ≫ X.map (Prod.mkHom (𝟙 d) f.op) = cX q := fun f hf ↦ loopsSubcomplex_ι_comp hf
  have hιU : ∀ {q : MultiSimplex (k + 1)} (f : q ⟶ p), CollapsesOuter f →
      ιU ≫ U.map (Prod.mkHom (𝟙 d) f.op) = cU q := fun f hf ↦ loopsSubcomplex_ι_comp hf
  have h₀ : ∀ a, ιX ≫ X.map (vertexHom D (Fin.castAdd 1 i) x a) =
      cU p ≫ η.app x ≫ X.map (vertexHom D (Fin.castAdd 1 i) x a) := fun a ↦
    (hιX _ (hv a)).trans ((hconstX _).symm.trans
      ((congrArg (· ≫ _) (hη' p).symm).trans (Category.assoc _ _ _)))
  obtain ⟨w, ⟨hw₁, hw₂⟩, huniq⟩ := hη x ιX (cU p) h₀
  have hmem : SSet.Subcomplex.range w ≤ LU := by
    refine range_le_loopsSubcomplex (X := Ud) (c := c) (j := j.unop) w fun q f hf ↦ ?_
    change w ≫ U.map (Prod.mkHom (𝟙 d) f.op) = cU q
    let y : D × (MultiSimplex (k + 1))ᵒᵖ := (d, op q)
    let g : x ⟶ y := Prod.mkHom (𝟙 d) f.op
    obtain ⟨w', -, hun⟩ := hη y (cX q : (LX : SSet.{u}) ⟶ _) (cU q) fun b ↦
      (congrArg (· ≫ _) (hη' q).symm).trans (Category.assoc _ _ _)
    refine (hun (w ≫ U.map g) ⟨?_, fun b ↦ ?_⟩).trans (hun _ ⟨hη' q, fun _ ↦ rfl⟩).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (w ≫ ·) (η.naturality g)).trans ?_)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hw₁).trans (hιX f hf))
    · have e : ∀ v : (LX : SSet.{u}) ⟶ U.obj x,
          (v ≫ U.map g) ≫ U.map (vertexHom D (Fin.castAdd 1 i) y b) =
            (v ≫ U.map (vertexHom D (Fin.castAdd 1 i) x
                ((g.2.unop (Fin.castAdd 1 i)).toOrderHom b))) ≫
              U.map ((incl D (Fin.castAdd 1 i)).map
                ((retraction D (Fin.castAdd 1 i)).map g)) := fun v ↦ by
        rw [Category.assoc, Category.assoc, ← U.map_comp, ← U.map_comp, vertexHom_naturality]
      exact (e w).trans ((congrArg (· ≫ _) (hw₂ _)).trans
        ((e (cU p)).symm.trans (congrArg (· ≫ _) (hconst f))))
  refine ⟨SSet.Subcomplex.lift w hmem, (cancel_mono LU.ι).1 ?_, (cancel_mono LX.ι).1 hw₁⟩
  let φ : (LU : SSet.{u}) ⟶ (LX : SSet.{u}) := (loopsMap (k := k) (n := 1) ηd c).app j
  obtain ⟨w', -, hun⟩ := hη x (φ ≫ ιX) (cU p) fun a ↦
    (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) (h₀ a)).trans
      (((Category.assoc _ _ _).symm).trans (congrArg (· ≫ _) (SSet.comp_const _ _))))
  refine (hun (φ ≫ w) ⟨?_, fun a ↦ ?_⟩).trans (hun ιU ⟨rfl, fun a ↦ ?_⟩).symm
  · exact (Category.assoc _ _ _).trans (congrArg (φ ≫ ·) hw₁)
  · exact (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) (hw₂ a)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (SSet.comp_const _ _))))
  · exact (hιU _ (hv a)).trans (hconst _).symm

/-- An injectively fibrant diagram of uple Segal spaces receives an injective fibration from a
diagram of underlying fold Segal spaces with the same loops in all but the last direction. -/
theorem exists_underlying_loops {X : D × (MultiSimplex (k + 1))ᵒᵖ ⥤ SSet.{u}}
    (hX : IsInjectivelyFibrant X) (hS : ∀ d, IsNUpleSegalSpace (Prod.sectR d _ ⋙ X)) :
    ∃ (U : D × (MultiSimplex (k + 1))ᵒᵖ ⥤ SSet.{u}) (η : U ⟶ X),
      IsInjectiveFibration η ∧
      (∀ d, IsUnderlyingNFold (Functor.whiskerLeft (Prod.sectR d _) η)) ∧
      ∀ d (c : MultiSimplicialSpace.Object (Prod.sectR d (MultiSimplex (k + 1))ᵒᵖ ⋙ U)),
        IsIso (loopsMap (k := k) (n := 1) (Functor.whiskerLeft (Prod.sectR d _) η) c) := by
  suffices ∀ m ≤ k, ∃ (U : D × (MultiSimplex (k + 1))ᵒᵖ ⥤ SSet.{u}) (η : U ⟶ X),
      IsInjectivelyFibrant U ∧ IsInjectiveFibration η ∧
      (∀ i : Fin (k + 1), (i : ℕ) < m → IsConstantAbove U i) ∧
      (∀ W, (∀ i, IsConstantAbove W i) → IsWeakEquivalence (mapSpace.postcomp W η)) ∧
      (∀ d, IsNUpleSegalSpace (Prod.sectR d _ ⋙ U)) ∧
      ∀ d (c : MultiSimplicialSpace.Object (Prod.sectR d (MultiSimplex (k + 1))ᵒᵖ ⋙ U)),
        IsIso (loopsMap (k := k) (n := 1) (Functor.whiskerLeft (Prod.sectR d _) η) c) by
    obtain ⟨U, η, hU, hη, hc, hu, hs, hl⟩ := this k le_rfl
    refine ⟨U, η, hη, fun d ↦
      { isNFold := ⟨hs d, fun i v hv ↦ ?_⟩
        fibrant_source := hU.sectR d
        fibrant_target := hX.sectR d
        universal := fun W hW ↦ (mapSpace.isWeakEquivalence_postcomp_sectR_iff W η).2
          (hu _ fun i ↦ isConstantAbove_sliceSpread hW d i) }, hl⟩
    by_cases h : (i : ℕ) < k
    · exact hc i h ⟨(d, op v), hv⟩
    have : IsIso (toZeroAbove i v) := (isIso_pi_iff _).2 fun l ↦ by
      have hl : ¬ i < l := fun hl ↦ h (by have := Fin.lt_def.1 hl; omega)
      rw [toZeroAbove, dif_neg hl]
      exact (eqToIso (if_neg hl).symm).isIso_hom
    exact IsWeakEquivalence.of_isIso _
  intro m
  induction m with
  | zero =>
    refine fun _ ↦ ⟨X, 𝟙 X, hX, fun _ _ _ _ _ ↦ inferInstance,
      fun i h ↦ absurd h (Nat.not_lt_zero _),
      fun W _ ↦ (mapSpace.postcomp_id W X).symm ▸ IsWeakEquivalence.id _, hS, fun d c ↦ ?_⟩
    exact ⟨⟨𝟙 _, rfl, rfl⟩⟩
  | succ m ih =>
    intro hm
    obtain ⟨U, η, hU, hη, hc, hu, hs, hl⟩ := ih (Nat.le_of_succ_le hm)
    obtain ⟨U', ε, hU', hε, hcart, hi, hlow, hu', hs', -, -⟩ :=
      exists_step hU (Fin.castAdd 1 (⟨m, hm⟩ : Fin k))
    refine ⟨U', ε ≫ η, hU', hε.comp hη, fun i h ↦ ?_, fun W hW ↦ ?_, hs' hs, fun d c ↦ ?_⟩
    · obtain h | h := (Nat.lt_succ_iff.1 h).lt_or_eq
      · exact hlow i (Fin.lt_def.2 h) (hc i h)
      · exact (Fin.ext h : i = Fin.castAdd 1 ⟨m, hm⟩) ▸ hi
    · rw [mapSpace.postcomp_comp]
      exact (hu' W (hW _)).comp (hu W hW)
    · have := hcart.isIso_loopsMap d c
      have := hl d (Object.map (Functor.whiskerLeft (Prod.sectR d _) ε) c)
      exact inferInstanceAs (IsIso
        (loopsMap (k := k) (n := 1) (Functor.whiskerLeft (Prod.sectR d _) ε) c ≫
          loopsMap (Functor.whiskerLeft (Prod.sectR d _) η) _))

end vertexProducts

namespace MultiSimplicialSpace

/-- An injectively fibrant uple Segal space receives an injective fibration from an underlying
fold Segal space with the same loops in all but the last direction. -/
theorem exists_underlying_loops {X : MultiSimplicialSpace.{u} (k + 1)}
    (hX' : IsInjectivelyFibrant X) (hX : X.IsNUpleSegalSpace) :
    ∃ (U : MultiSimplicialSpace.{u} (k + 1)) (η : U ⟶ X),
      IsInjectiveFibration η ∧ IsUnderlyingNFold η ∧
      ∀ c : U.Object, IsIso (loopsMap (k := k) (n := 1) η c) := by
  let E := prod.leftUnitorEquivalence.{0} (MultiSimplex (k + 1))ᵒᵖ
  obtain ⟨U', η, hη, hfold, hl⟩ := vertexProducts.exists_underlying_loops
    (X := E.functor ⋙ X) (hX'.comp_equivalence E) fun _ ↦ hX
  let σ := Prod.sectR (⟨⟨⟩⟩ : Discrete PUnit.{1}) (MultiSimplex (k + 1))ᵒᵖ
  let η₁ : σ ⋙ U' ⟶ X := Functor.whiskerLeft σ η
  have hη₁ : IsUnderlyingNFold η₁ := hfold ⟨⟨⟩⟩
  refine ⟨σ ⋙ U', η₁, ?_, hη₁, fun c ↦ ?_⟩
  · exact hη.comp_equivalence E.symm
  · exact hl ⟨⟨⟩⟩ c

/-- The underlying fold Segal space of an injectively fibrant uple Segal space has the same loops
in all but the last direction. -/
theorem IsUnderlyingNFold.isLevelwiseWeakEquivalence_loopsMap
    {U X : MultiSimplicialSpace.{u} (k + 1)} {ι : U ⟶ X} (hι : IsUnderlyingNFold ι)
    (hX : X.IsNUpleSegalSpace) (c : U.Object) :
    IsLevelwiseWeakEquivalence (loopsMap (k := k) (n := 1) ι c) := by
  obtain ⟨U', η₁, hη, hη₁, hl⟩ := exists_underlying_loops hι.fibrant_target hX
  have hfib := IsInjectiveFibration.fibration_postcomp hη U
  have : SSet.KanComplex (mapSpace U X) := mapSpace.kanComplex hι.fibrant_target
  obtain ⟨φ, hφ⟩ := surjective_app_zero_of_rlp
    (IsWeakEquivalence.rlp_of_fibration (hη₁.universal U hι.isNFold)) (mapSpace.ofHom ι)
  obtain ⟨f, rfl⟩ := mapSpace.ofHom_surjective φ
  rw [mapSpace.postcomp_ofHom] at hφ
  have e : f ≫ η₁ = ι := mapSpace.ofHom_injective hφ
  subst e
  have hf : IsLevelwiseWeakEquivalence f :=
    mapSpace.isLevelwiseWeakEquivalence_of_postcomp f hι.fibrant_source hη₁.fibrant_source
      ((IsWeakEquivalence.comp_iff_left (hη₁.universal U hι.isNFold)).1
        (mapSpace.postcomp_comp U f η₁ ▸ hι.universal U hι.isNFold))
      ((IsWeakEquivalence.comp_iff_left (hη₁.universal _ hη₁.isNFold)).1
        (mapSpace.postcomp_comp _ f η₁ ▸ hι.universal _ hη₁.isNFold))
  have := hl (Object.map f c)
  intro j
  have e : (loopsMap (k := k) (n := 1) (f ≫ η₁) c).app j =
      (loopsMapTo (k := k) (n := 1) f (c := c) (c' := Object.map f c) rfl).app j ≫
        (loopsMap (k := k) (n := 1) η₁ (Object.map f c)).app j :=
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext rfl
  exact e ▸ (isLevelwiseWeakEquivalence_loopsMapTo hι.fibrant_source hη₁.fibrant_source hf
    (c := c) (c' := Object.map f c) rfl j).comp
      (IsWeakEquivalence.of_isIso ((loopsMap (k := k) (n := 1) η₁ (Object.map f c)).app j))

end MultiSimplicialSpace

end Canon
