import Canon.Lemmas.CategoryTheory.DualityFunctor
import Canon.Lemmas.CombinatorialMap.FaceSetReduction
import Canon.Lemmas.CombinatorialMap.MoveExistence
import Canon.Lemmas.StringNet.EdgeMoveUnitary
import Canon.Lemmas.StringNet.FaceConfig
import Canon.Lemmas.StringNet.LoopsRebase
import Canon.Lemmas.StringNet.LoopsReorient
import Canon.Lemmas.StringNet.Multilinear
import Canon.Lemmas.StringNet.ReorientUnitary
import Canon.Lemmas.StringNet.StateRebase
import Canon.Lemmas.StringNet.TurnUnitary
import Canon.Lemmas.StringNet.VertexMoveUnitary
import Canon.Lemmas.StringNet.VertexNet
import Canon.Lemmas.StringNet.VertexNetLoop
import Canon.Lemmas.StringNet.VertexNetSurjective
import Canon.Lemmas.StringNet.VertexPassing

/-!
# The functional of the closed sphere on a cycle between two faces

On a cell decomposition of the sphere that is a cycle between two faces `f` and `g`, a nonzero
functional on string nets that lets loops around the vertices out at the price of their dimensions
pairs the colours of the vertex in `f` with those of the vertex in `g` isometrically, up to one
positive constant that does not depend on the colours of the strands. The proof erases a vertex
at a time, after turning and reorienting, which keep inner products, and ends with one strand,
across which the vertex in `f` is slid.

## Main definitions

* `StringNet.IsFlatAcross`: the amplitudes across two faces are an isometry times a constant.

## Main results

* `StringNet.daggerInner_turnEquiv`: turning a vertex keeps inner products.
* `StringNet.exists_mk_eq_slide`: with one strand, a vertex is slid across it by an isometry.
* `StringNet.exists_pos_isFlatAcross`: the isometry.
-/

universe v u t

open CategoryTheory MonoidalCategory Autonomous TensorCat DaggerCategory
open scoped ComplexConjugate

namespace StringNet

section Frame

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsFusion ℂ C] [IsCStarFusion C]

variable (B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W))
  (hB : ∀ W i j, B W i ≫ dagger (B W j) = if i = j then 𝟙 (𝟙_ C) else 0)

omit [IsCStarFusion C] in
include hB in
/-- Sums of products over a frame are carried along by a surjective map that keeps inner
products. -/
theorem sum_mul_conj_frame_comp {W W' : C} (U : (𝟙_ C ⟶ W) →ₗ[ℂ] (𝟙_ C ⟶ W'))
    (hU : ∀ u v, daggerInner (U u) (U v) = daggerInner u v) (hsurj : Function.Surjective U)
    (L L' : (𝟙_ C ⟶ W') →ₗ[ℂ] ℂ) :
    ∑ i, L (U (B W i)) * conj (L' (U (B W i))) = ∑ j, L (B W' j) * conj (L' (B W' j)) := by
  have := IsFusion.simple_unit ℂ C
  have hexp : ∀ z : 𝟙_ C ⟶ W', ∑ i, daggerInner z (U (B W i)) • U (B W i) = z := fun z => by
    obtain ⟨w, rfl⟩ := hsurj z
    conv_rhs => rw [← sum_daggerInner_smul_frame B hB w]
    simp only [map_sum, map_smul, hU]
  calc ∑ i, L (U (B W i)) * conj (L' (U (B W i)))
      = ∑ i, L (∑ j, daggerInner (U (B W i)) (B W' j) • B W' j) * conj (L' (U (B W i))) := by
        simp only [sum_daggerInner_smul_frame B hB]
    _ = ∑ j, L (B W' j) * conj (L' (∑ i, daggerInner (B W' j) (U (B W i)) • U (B W i))) := by
        simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, map_mul,
          conj_daggerInner]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by simp only [hexp]

end Frame

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsFusion ℂ C] [IsCStarFusion C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] [DecidableEq F] [DecidableEq F']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  (B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W))
  (hB : ∀ W i j, B W i ≫ dagger (B W j) = if i = j then 𝟙 (𝟙_ C) else 0)
  (hU : ∀ X : C, dagger (η_ X (Xᘁ : C)) = pivotalEvaluation X)

section OneLeg

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] [IsFusion ℂ C] [IsCStarFusion C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] in
/-- A vertex with one leg, followed by morphisms on the legs. -/
theorem comp_listMap_of_eq_singleton {L : Type t} {A A' : L → C} (G : ∀ x, A x ⟶ A' x)
    {l : List L} {a : L} (h : l = [a]) {Z : C} (z : Z ⟶ A a) :
    (z ≫ (castIso A h ≪≫ ρ_ (A a)).inv) ≫ listMap G l =
      (z ≫ G a) ≫ (castIso A' h ≪≫ ρ_ (A' a)).inv := by
  subst h
  simp only [castIso_refl, Iso.refl_trans, listMap_cons, listMap_nil, tensorHom_id, Category.assoc,
    rightUnitor_inv_naturality]
  exact congrArg _ (comp_whiskerRight _ _ _).symm

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] [IsFusion ℂ C] [IsCStarFusion C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [PivotalCategoryB C] [IsSpherical C] in
/-- A vertex on a strand in its direction is made from the unit by the morphism that it is. -/
theorem exists_slide_of_true : ∀ b, b = true → ∀ Y : C, ∃ (p : signed b Y = Y)
    (q : 𝟙_ C = mixed b (𝟙_ C) Y) (e : 𝟙_ C = signed b (𝟙_ C)), ∀ u : 𝟙_ C ⟶ signed b Y,
      eqToHom q ≫ toTarget b (u ≫ eqToHom p) = u ∧
        eqToHom q ≫ toSource b (u ≫ eqToHom p) = eqToHom e := by
  rintro b rfl Y
  exact ⟨rfl, rfl, rfl, fun u =>
    ⟨(Category.id_comp _).trans (Category.comp_id u), Category.comp_id _⟩⟩

omit [IsSpherical C] in
include hU in
/-- A morphism from the unit object slid along a strand against its direction keeps inner
products. -/
theorem exists_slide_of_false : ∀ b, b = false → ∀ Y : C,
    ∃ q : signed b Y = mixed b (𝟙_ C) Y,
      (∀ g₀ : 𝟙_ C ⟶ Y, eqToHom q ≫ toTarget b g₀ = 𝟙 _) ∧
      ∀ g₀ g₁ : 𝟙_ C ⟶ Y, dagger (eqToHom q ≫ toSource b g₁) ≫ eqToHom q ≫ toSource b g₀ =
        daggerInner g₀ g₁ • 𝟙 (signed b (𝟙_ C)) := by
  have := IsFusion.simple_unit ℂ C
  rintro b rfl Y
  refine ⟨rfl, fun g₀ => Category.id_comp _, fun g₀ g₁ => ?_⟩
  have key : ∀ (A : C) [Simple A] (u v : A ⟶ Y),
      dagger (rightAdjointMate v) ≫ rightAdjointMate u = daggerInner u v • 𝟙 (Aᘁ : C) :=
    fun A _ u v => by
      rw [dagger_rightAdjointMate hU, ← comp_rightAdjointMate, comp_dagger_eq_daggerInner_smul,
        rightAdjointMate_smul, rightAdjointMate_id]
  erw [Category.id_comp, Category.id_comp]
  exact key (𝟙_ C) g₀ g₁

omit [MonoidalCategory C] [IsFusion ℂ C] [IsCStarFusion C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] in
/-- Unitary isomorphisms on both sides keep a multiple of an isometry such. -/
theorem dagger_conj_comp_conj {P Q P' Q' : C} (i : P ≅ P') (j : Q ≅ Q') (m m' : P' ⟶ Q') (c : ℂ)
    (hi : dagger i.hom = i.inv) (hj : dagger j.hom = j.inv) (hm : dagger m' ≫ m = c • 𝟙 Q') :
    dagger (i.hom ≫ m' ≫ j.inv) ≫ i.hom ≫ m ≫ j.inv = c • 𝟙 Q := by
  have hj' : dagger j.inv = j.hom := by rw [← hj, dagger_dagger]
  simp only [dagger_comp, hi, hj', Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hm]
  simp

end OneLeg

/-- The amplitudes of `φ` with the vertex in `g` running through a frame are an isometry of the
vertices in `f`, times the square root of `c`. -/
def IsFlatAcross (φ : space ℂ C M o base →ₗ[ℂ] ℂ) (f g : F) (c : ℝ) : Prop :=
  ∀ (X : E → C) (ψ ψ' : ∀ h, 𝟙_ C ⟶ boundaryWord M o base X h),
    ∑ i, φ (mk ℂ M o base X (Function.update ψ g (B _ i))) *
        conj (φ (mk ℂ M o base X (Function.update ψ' g (B _ i)))) =
      c * daggerInner (ψ f) (ψ' f)

omit [IsCStarFusion C] [IsSpherical C] in
include hB in
/-- Amplitudes that are flat stay flat when the functional is composed with a map of string nets
that acts on the vertices by maps that keep inner products. -/
theorem IsFlatAcross.of_comp (τ : space ℂ C M o base →ₗ[ℂ] space ℂ C M' o' base') (e : F' → F)
    (he : Function.Injective e) (col : (E → C) → E' → C)
    (U : ∀ (X : E → C) h', (𝟙_ C ⟶ boundaryWord M o base X (e h')) →ₗ[ℂ]
      (𝟙_ C ⟶ boundaryWord M' o' base' (col X) h'))
    (hinner : ∀ X h' u v, daggerInner (U X h' u) (U X h' v) = daggerInner u v)
    (hsurj : ∀ X h', Function.Surjective (U X h'))
    (hτ : ∀ X ψ, τ (mk ℂ M o base X ψ) =
      mk ℂ M' o' base' (col X) fun h' => U X h' (ψ (e h')))
    {φ : space ℂ C M o base →ₗ[ℂ] ℂ} {φ' : space ℂ C M' o' base' →ₗ[ℂ] ℂ}
    (hφ : φ' ∘ₗ τ = φ) {f' g' : F'} {c : ℝ} (h : IsFlatAcross B φ' f' g' c) :
    IsFlatAcross B φ (e f') (e g') c := by
  intro X ψ ψ'
  let L : (∀ h, 𝟙_ C ⟶ boundaryWord M o base X h) →
      (𝟙_ C ⟶ boundaryWord M' o' base' (col X) g') →ₗ[ℂ] ℂ := fun ξ =>
    φ' ∘ₗ (mkMultilinear ℂ M' o' base' (col X)).toLinearMap (fun h' => U X h' (ξ (e h'))) g'
  have key : ∀ ξ w, φ (mk ℂ M o base X (Function.update ξ (e g') w)) = L ξ (U X g' w) := by
    intro ξ w
    rw [← hφ, LinearMap.comp_apply, hτ]
    refine congrArg φ' (congrArg (mk ℂ M' o' base' (col X)) (funext fun h' => ?_))
    by_cases hh : h' = g'
    · subst hh
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hh, Function.update_of_ne fun h1 => hh (he h1)]
  simp only [key]
  rw [sum_mul_conj_frame_comp B hB _ (hinner X g') (hsurj X g') (L ψ) (L ψ'), ← hinner X f']
  exact h (col X) (fun h' => U X h' (ψ (e h'))) fun h' => U X h' (ψ' (e h'))

section Transport

include hB hU

omit [IsSpherical C] in
/-- Flat amplitudes stay flat in another orientation of the edges. -/
theorem IsFlatAcross.of_reorient {φ : space ℂ C M o base →ₗ[ℂ] ℂ} {o₁ : Orientation M} {f g : F}
    {c : ℝ} (h : IsFlatAcross B (φ ∘ₗ (reorient ℂ M o o₁ base).symm.toLinearMap) f g c) :
    IsFlatAcross B φ f g c := by
  refine IsFlatAcross.of_comp B hB (reorient ℂ M o o₁ base).toLinearMap id Function.injective_id
    (reverseColour M o o₁) (fun X f => Linear.rightComp ℂ (𝟙_ C)
      (listMap (fun d => (reverseLegIso M o o₁ X d).hom) (walk M (base f))))
    (fun X f u v => ?_) (fun X f w => ?_) (fun X ψ => reorient_mk ℂ M o o₁ base X ψ)
    (LinearMap.ext fun x => by simp) h
  · simp only [Linear.rightComp_apply]
    have hd : listMap (fun d => (reverseLegIso M o o₁ X d).hom) (walk M (base f)) ≫
        dagger (listMap (fun d => (reverseLegIso M o o₁ X d).hom) (walk M (base f))) = 𝟙 _ := by
      rw [dagger_listMap, ← listMap_comp, listMap_congr (g' := fun d => 𝟙 _) fun d _ => ?_,
        listMap_id]
      exact (congrArg _ (dagger_reverseLeg_hom hU _ _ _ _ _)).trans (Iso.hom_inv_id _)
    refine (daggerInner_comp_left _ _ _).trans (congrArg (daggerInner u) ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (v ≫ ·) hd).trans (Category.comp_id v))
  · refine ⟨w ≫ listMap (fun d => (reverseLegIso M o o₁ X d).inv) (walk M (base f)), ?_⟩
    simp only [Linear.rightComp_apply, Category.assoc, ← listMap_comp, Iso.inv_hom_id, listMap_id]
    exact Category.comp_id w

/-- Flat amplitudes stay flat for other first sides of the faces. -/
theorem IsFlatAcross.of_rebase {φ : space ℂ C M o base →ₗ[ℂ] ℂ} {base₁ : F → D}
    (hb : ∀ f, M.face (base f) = M.face (base₁ f)) {f g : F} {c : ℝ}
    (h : IsFlatAcross B (φ ∘ₗ (rebase ℂ o hb).symm.toLinearMap) f g c) :
    IsFlatAcross B φ f g c :=
  IsFlatAcross.of_comp B hB (rebase ℂ o hb).toLinearMap id Function.injective_id id
    (fun X f => (turnWalkLinear ℂ (leg M o X) (hb f)).toLinearMap)
    (fun _ _ u v => daggerInner_turnList hU _ _ _ _ _ u v)
    (fun _ _ => LinearEquiv.surjective _) (fun X ψ => rebase_mk ℂ o hb X ψ)
    (LinearMap.ext fun x => by simp) h

omit [IsSpherical C] in
/-- Flat amplitudes stay flat before a vertex is erased. -/
theorem IsFlatAcross.of_eraseVertex {ι : D' → D} {d : D} (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) {φ : space ℂ C M o base →ₗ[ℂ] ℂ}
    {φ' : space ℂ C M' o' base' →ₗ[ℂ] ℂ}
    (hφ : φ' ∘ₗ eraseVertexNetOfCompatible ℂ h ho hbase hbase' = φ) {f g : F} {c : ℝ}
    (hflat : IsFlatAcross B φ' (h.faceEquiv.symm f) (h.faceEquiv.symm g) c) :
    IsFlatAcross B φ f g c := by
  have he : ∀ f', M.face (ι (base' f')) = h.faceEquiv f' := fun f' => by
    rw [← h.faceEquiv_face, hbase']
  have key := IsFlatAcross.of_comp B hB _ (fun f' => M.face (ι (base' f')))
    (fun a b hab => h.faceEquiv.injective (by rwa [← he, ← he]))
    (eraseVertexColour M ι d o') (fun X f' => Linear.rightComp ℂ (𝟙_ C)
      (wordIso h ho hbase X f').hom)
    (fun X f' u v => by
      simp only [Linear.rightComp_apply]
      exact daggerInner_comp_iso_hom _ (dagger_wordIso_hom hU h ho hbase X f') u v)
    (fun X f' w => ⟨w ≫ (wordIso h ho hbase X f').inv, by simp⟩)
    (fun X ψ => eraseVertexNetOfCompatible_mk ℂ h ho hbase hbase' X ψ) hφ hflat
  simpa only [he, Equiv.apply_symm_apply] using key

end Transport

omit [IsSpherical C] in
include hU in
/-- With one strand between two faces, the vertex in one face can be slid to the other, where it
becomes an isometry of the inner product. -/
theorem exists_mk_eq_slide [Subsingleton E] {f g : F} (hall : ∀ h, h = f ∨ h = g) (hfg : f ≠ g)
    (hw : ∀ h, walk M (base h) = [base h]) (hof : o.1 (base f) = true)
    (hog : o.1 (base g) = false) (e₀ : 𝟙_ C = leg M o (fun _ : E => 𝟙_ C) (base f)) (X : E → C) :
    ∃ K : (𝟙_ C ⟶ boundaryWord M o base X f) →
        (boundaryWord M o base X g ⟶ boundaryWord M o base (fun _ => 𝟙_ C) g),
      (∀ u u', dagger (K u') ≫ K u = daggerInner u u' • 𝟙 _) ∧
      ∀ ψ : ∀ h, 𝟙_ C ⟶ boundaryWord M o base X h, mk ℂ M o base X ψ =
        mk ℂ M o base (fun _ => 𝟙_ C) (Function.update (Function.update 0 f
          (eqToHom e₀ ≫ (castIso (leg M o fun _ => 𝟙_ C) (hw f) ≪≫ ρ_ _).inv)) g
            (ψ g ≫ K (ψ f))) := by
  obtain ⟨p, q, e₁, hpq⟩ := exists_slide_of_true (o.1 (base f)) hof (X (M.edge (base f)))
  obtain ⟨q', hq', hq''⟩ := exists_slide_of_false hU (o.1 (base g)) hog (X (M.edge (base g)))
  let g₀ : (𝟙_ C ⟶ boundaryWord M o base X f) → ∀ e, 𝟙_ C ⟶ X e := fun u e =>
    (u ≫ (castIso (leg M o X) (hw f) ≪≫ ρ_ _).hom ≫ eqToHom p) ≫
      eqToHom (congrArg X (Subsingleton.elim _ _))
  refine ⟨fun u => (castIso (leg M o X) (hw g) ≪≫ ρ_ _).hom ≫
    (eqToHom q' ≫ toSource (o.1 (base g)) (g₀ u (M.edge (base g)))) ≫
      (castIso (leg M o fun _ => 𝟙_ C) (hw g) ≪≫ ρ_ _).inv, fun u u' => ?_, fun ψ => ?_⟩
  · have hunit : ∀ (A : D → C) (h : F), dagger (castIso A (hw h) ≪≫ ρ_ (A (base h))).hom =
        (castIso A (hw h) ≪≫ ρ_ (A (base h))).inv := fun A h =>
      dagger_trans_hom (dagger_castIso_hom A (hw h)) (IsUnitaryFusion.dagger_rightUnitor _)
    refine dagger_conj_comp_conj _ _ _ _ _ (hunit _ _) (hunit _ _) ((hq'' _ _).trans ?_)
    refine congrArg (fun z : ℂ => z • 𝟙 _) ?_
    simp only [g₀, ← Category.assoc, daggerInner_comp_eqToHom]
    exact daggerInner_comp_iso_hom _ (hunit _ _) u u'
  let A : D → C := fun d => mixed (o.1 d) (𝟙_ C) (X (M.edge d))
  let ν : ∀ h, 𝟙_ C ⟶ listObj A (walk M (base h)) :=
    Function.update (Function.update 0 f (eqToHom q ≫ (castIso A (hw f) ≪≫ ρ_ _).inv)) g
      ((ψ g ≫ (castIso (leg M o X) (hw g) ≪≫ ρ_ _).hom ≫ eqToHom q') ≫
        (castIso A (hw g) ≪≫ ρ_ _).inv)
  have hgf : g₀ (ψ f) (M.edge (base f)) =
      (ψ f ≫ (castIso (leg M o X) (hw f) ≪≫ ρ_ _).hom) ≫ eqToHom p := by
    simp [g₀]
  have htgt : (fun h => ν h ≫ listMap (fun d => toTarget (o.1 d) (g₀ (ψ f) (M.edge d)))
      (walk M (base h))) = ψ := funext fun h => by
    rcases hall h with rfl | rfl
    · simp only [ν, Function.update_of_ne hfg, Function.update_self]
      refine (comp_listMap_of_eq_singleton (A := A) (A' := leg M o X) _ (hw _) _).trans ?_
      rw [hgf]
      erw [(hpq _).1]
      simp
    · simp only [ν, Function.update_self]
      refine (comp_listMap_of_eq_singleton (A := A) (A' := leg M o X) _ (hw _) _).trans ?_
      simp only [Category.assoc]
      erw [reassoc_of% hq']
      simp
  conv_lhs => rw [← htgt]
  refine ((mk_slide (k := ℂ) (M := M) (o := o) (base := base) (g₀ (ψ f)) ν).symm.trans ?_)
  refine congrArg (mk ℂ M o base fun _ => 𝟙_ C) (funext fun h => ?_)
  rcases hall h with rfl | rfl
  · simp only [ν, Function.update_of_ne hfg, Function.update_self]
    refine (comp_listMap_of_eq_singleton (A := A) (A' := leg M o fun _ => 𝟙_ C) _ (hw _) _).trans ?_
    rw [hgf]
    erw [(hpq _).2]
  · simp only [ν, Function.update_self]
    refine (comp_listMap_of_eq_singleton (A := A) (A' := leg M o fun _ => 𝟙_ C) _ (hw _) _).trans ?_
    simp only [Category.assoc]

omit [IsSpherical C] in
include hB hU in
/-- One strand between two faces: the vertex in one face is slid to the other. -/
theorem exists_pos_isFlatAcross_of_subsingleton [Subsingleton E] {f g : F}
    (hall : ∀ h, h = f ∨ h = g) (hfg : f ≠ g) (hw : ∀ h, walk M (base h) = [base h])
    (hof : o.1 (base f) = true) (hog : o.1 (base g) = false)
    (φ : space ℂ C M o base →ₗ[ℂ] ℂ) (hφ : φ ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ IsFlatAcross B φ f g c := by
  have := IsFusion.simple_unit ℂ C
  have e₀ : 𝟙_ C = leg M o (fun _ : E => 𝟙_ C) (base f) := by rw [leg, hof]; rfl
  choose K hK hval using exists_mk_eq_slide hU hall hfg hw hof hog e₀
  let L := φ ∘ₗ (mkMultilinear ℂ M o base fun _ => 𝟙_ C).toLinearMap
    (Function.update 0 f (eqToHom e₀ ≫ (castIso (leg M o fun _ => 𝟙_ C) (hw f) ≪≫ ρ_ _).inv)) g
  have hL : ∀ X ψ, φ (mk ℂ M o base X ψ) = L (ψ g ≫ K X (ψ f)) := fun X ψ => by
    rw [hval X ψ]
    rfl
  -- the functional as an inner product
  obtain ⟨r, hLr⟩ : ∃ r, ∀ z, L z = daggerInner z r :=
    ⟨∑ j, conj (L (B _ j)) • B _ j, fun z => by
      conv_lhs => rw [← sum_daggerInner_smul_frame B hB z]
      rw [map_sum, daggerInner_sum_smul_right]
      simp only [map_smul, smul_eq_mul, Complex.conj_conj, mul_comm]⟩
  clear_value L
  have hr : r ≠ 0 := fun h0 => hφ (hom_ext fun X ψ => by
    rw [hL, hLr, h0, ← conj_daggerInner, daggerInner_zero_left, map_zero, LinearMap.zero_apply])
  have hnn := Complex.nonneg_iff.1 (daggerInner_self_nonneg r)
  have hc : ((daggerInner r r).re : ℂ) = daggerInner r r := Complex.ext rfl hnn.2
  refine ⟨(daggerInner r r).re, lt_of_le_of_ne hnn.1 fun h0 => hr
    ((daggerInner_self_eq_zero_iff r).1 (by rw [← hc, ← h0, Complex.ofReal_zero])),
    fun X ψ ψ' => ?_⟩
  simp only [hL, hLr, Function.update_self, Function.update_of_ne hfg, daggerInner_comp_left]
  simp only [conj_daggerInner]
  have hpar : ∀ {W : C} (a b : 𝟙_ C ⟶ W),
      ∑ i, daggerInner (B W i) a * daggerInner b (B W i) = daggerInner b a := fun a b => by
    conv_rhs => rw [← sum_daggerInner_smul_frame B hB b]
    simp only [daggerInner_sum_left, daggerInner_smul_left, mul_comm]
  refine (hpar _ _).trans ?_
  rw [daggerInner_comp_left, Category.assoc]
  rw [show r ≫ dagger (K X (ψ f)) ≫ dagger (dagger (K X (ψ' f))) =
    r ≫ (dagger (K X (ψ f)) ≫ K X (ψ' f)) by rw [dagger_dagger], hK, Linear.comp_smul,
    Category.comp_id, daggerInner_smul_right, hc, conj_daggerInner, mul_comm]

include hB hU in
/-- **The functional on a cycle.** On a map with two faces `f` and `g` all of whose vertices have
valency two, the amplitudes of a nonzero functional on string nets that lets loops around the
vertices out at the price of their dimensions are flat across the faces. -/
theorem exists_pos_isFlatAcross (hv : ∀ z, M.rot (M.rot z) = z ∧ M.rot z ≠ z) {f g : F}
    (hfg : f ≠ g) (hall : ∀ h, h = f ∨ h = g) (hbase : ∀ h, M.face (base h) = h)
    (φ : space ℂ C M o base →ₗ[ℂ] ℂ) (hφ : φ ≠ 0)
    (hloop : ∀ p X, φ ∘ₗ loops ℂ M o base (loopAt p X) = PivotalCategoryB.scalarDim ℂ X • φ) :
    ∃ c : ℝ, 0 < c ∧ IsFlatAcross B φ f g c := by
  classical
  induction hn : Nat.card E using Nat.strong_induction_on generalizing D V E F with
  | _ n ih =>
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  have hflip : ∀ x, M.face (M.flip x) ≠ M.face x := fun x =>
    (M.face_ne_of_forall_valence_two hv x).symm
  -- the strands run from `f` to `g`
  let o₁ : Orientation M := ⟨fun x => decide (M.face x = f), fun x => by
    rcases hall (M.face x) with hx | hx <;> rcases hall (M.face (M.flip x)) with hx' | hx'
    · exact absurd (hx'.trans hx.symm) (hflip x)
    · simp [hx, hx', hfg.symm]
    · simp [hx, hx', hfg.symm]
    · exact absurd (hx'.trans hx.symm) (hflip x)⟩
  suffices key : ∃ c : ℝ, 0 < c ∧
      IsFlatAcross B (φ ∘ₗ (reorient ℂ M o o₁ base).symm.toLinearMap) f g c from
    key.imp fun c h => ⟨h.1, h.2.of_reorient B hB hU⟩
  set φ₁ := φ ∘ₗ (reorient ℂ M o o₁ base).symm.toLinearMap with hφ₁
  have hφ₁0 : φ₁ ≠ 0 := fun h0 => hφ (LinearMap.ext fun x => by
    simpa [hφ₁] using LinearMap.congr_fun h0 (reorient ℂ M o o₁ base x))
  have hloop₁ : ∀ p X, φ₁ ∘ₗ loops ℂ M o₁ base (loopAt p X) =
      PivotalCategoryB.scalarDim ℂ X • φ₁ := fun p X => LinearMap.ext fun x => by
    obtain ⟨y, rfl⟩ := (reorient ℂ M o o₁ base).surjective x
    simpa [hφ₁, ← reorient_loops] using LinearMap.congr_fun (hloop p X) y
  clear_value φ₁
  by_cases hd : ∃ d, M.rot d ≠ M.flip d
  · -- a vertex with two edges is erased
    obtain ⟨d, hd⟩ := hd
    obtain ⟨D', V', E', F', _, M', ι, h⟩ := M.exists_isVertexErasure (hv d).1 (hv d).2 hd
    let base' : F' → D' := Function.surjInv M'.face_surjective
    have hbase' : ∀ f', M'.face (base' f') = f' := Function.surjInv_eq _
    let base₁ : F → D := fun k => ι (base' (h.faceEquiv.symm k))
    have hb₁ : ∀ k, M.face (base₁ k) = k := fun k => by
      rw [← h.faceEquiv_face, hbase', Equiv.apply_symm_apply]
    have hb : ∀ k, M.face (base k) = M.face (base₁ k) := fun k => (hbase k).trans (hb₁ k).symm
    have hbase₁ : ∀ f', base₁ (M.face (ι (base' f'))) = ι (base' f') := fun f' => by
      simp only [base₁, ← h.faceEquiv_face, hbase', Equiv.symm_apply_apply]
    set f' := h.faceEquiv.symm f with hf'
    set g' := h.faceEquiv.symm g
    have hv' : ∀ z, M'.rot (M'.rot z) = z ∧ M'.rot z ≠ z := fun z =>
      ⟨h.injective (by rw [h.rot_apply, h.rot_apply, (hv _).1]),
        fun e => (hv (ι z)).2 (by rw [← h.rot_apply, e])⟩
    have hall' : ∀ k, k = f' ∨ k = g' := fun k =>
      (hall (h.faceEquiv k)).imp (fun e => by rw [hf', ← e, Equiv.symm_apply_apply])
        fun e => by rw [← Equiv.symm_apply_apply h.faceEquiv k, e]
    let o' : Orientation M' := ⟨fun x => o₁.1 (ι x), fun x => by
      have hff := h.faceEquiv_face
      have hx := (M'.face_ne_of_forall_valence_two hv' x).symm
      change decide (M.face (ι (M'.flip x)) = f) = !decide (M.face (ι x) = f)
      rw [← hff, ← hff]
      rcases hall (h.faceEquiv (M'.face x)) with h1 | h1 <;>
        rcases hall (h.faceEquiv (M'.face (M'.flip x))) with h2 | h2
      · exact absurd (h.faceEquiv.injective (h2.trans h1.symm)) hx
      · simp [h1, h2, hfg.symm]
      · simp [h1, h2, hfg.symm]
      · exact absurd (h.faceEquiv.injective (h2.trans h1.symm)) hx⟩
    have ho : ∀ x, o'.1 x = o₁.1 (ι x) := fun _ => rfl
    let τ := eraseVertexNetOfCompatible (C := C) ℂ h ho hbase₁ hbase'
    set φ₂ := φ₁ ∘ₗ (rebase ℂ o₁ hb).symm.toLinearMap with hφ₂
    have hloop₂ : ∀ p X, φ₂ ∘ₗ loops ℂ M o₁ base₁ (loopAt p X) =
        PivotalCategoryB.scalarDim ℂ X • φ₂ := fun p X => LinearMap.ext fun x => by
      obtain ⟨y, rfl⟩ := (rebase ℂ o₁ hb).surjective x
      simpa [hφ₂, ← rebase_loops] using LinearMap.congr_fun (hloop₁ p X) y
    have hplaq : φ₂ ∘ₗ plaquette ℂ M o₁ base₁ (M.vert d) = φ₂ := by
      have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
      let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
      have hD := PivotalCategoryB.categoryDim_out_ne_zero ℂ (C := C)
      rw [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype] at hD
      refine LinearMap.ext fun x => ?_
      have hx : ∀ X : C, φ₂ (loops ℂ M o₁ base₁ (loopAt (M.vert d) X) x) =
          PivotalCategoryB.scalarDim ℂ X • φ₂ x := fun X => LinearMap.congr_fun (hloop₂ _ X) x
      unfold plaquette
      simp only [finsum_eq_sum_of_fintype, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.sum_apply, map_smul, map_sum, hx, smul_smul, ← Finset.sum_smul, ← sq,
        inv_mul_cancel₀ hD, one_smul]
    have hker : LinearMap.ker τ ≤ LinearMap.ker φ₂ := fun x hx => by
      rw [LinearMap.mem_ker, ← hplaq, LinearMap.comp_apply, LinearMap.mem_ker.1
        (ker_eraseVertexNetOfCompatible_le_ker_plaquette ℂ h ho hbase₁ hbase' hx), map_zero]
    have hsurj : Function.Surjective τ :=
      eraseVertexNetOfCompatible_surjective ℂ h ho hbase₁ hbase'
    let φ' := (LinearMap.ker τ).liftQ φ₂ hker ∘ₗ (τ.quotKerEquivOfSurjective hsurj).symm.toLinearMap
    have hφ' : ∀ x, φ' (τ x) = φ₂ x := fun x => by
      change (LinearMap.ker τ).liftQ φ₂ hker ((τ.quotKerEquivOfSurjective hsurj).symm (τ x)) = _
      rw [show (τ.quotKerEquivOfSurjective hsurj).symm (τ x) = Submodule.Quotient.mk x from
        (LinearEquiv.symm_apply_eq _).2 rfl]
      rfl
    have hφ'0 : φ' ≠ 0 := fun h0 => hφ₁0 (LinearMap.ext fun x => by
      have h1 : φ₂ (rebase ℂ o₁ hb x) = 0 := by rw [← hφ', h0, LinearMap.zero_apply]
      simpa [hφ₂] using h1)
    have hloop' : ∀ p X, φ' ∘ₗ loops ℂ M' o' base' (loopAt p X) =
        PivotalCategoryB.scalarDim ℂ X • φ' := fun p X => LinearMap.ext fun y => by
      obtain ⟨x, rfl⟩ := hsurj y
      rw [LinearMap.comp_apply, show loops ℂ M' o' base' (loopAt p X) (τ x) =
          τ (loops ℂ M o₁ base₁ (loopAt (h.vertMap p) X) x) from
        (LinearMap.congr_fun (eraseVertexNetOfCompatible_comp_loops_loopAt_vertMap ℂ h ho hbase₁
          hbase' p X) x).symm, hφ', LinearMap.smul_apply, hφ']
      exact LinearMap.congr_fun (hloop₂ _ X) x
    have : Finite E' := Finite.of_surjective _ M'.edge_surjective
    have hlt : Nat.card E' < n := by
      have := h.card_edge
      omega
    obtain ⟨c, hc, hflat⟩ := ih _ hlt hv' (fun e => hfg (h.faceEquiv.symm.injective e)) hall'
      hbase' φ' hφ'0 hloop' rfl
    exact ⟨c, hc, (IsFlatAcross.of_eraseVertex B hB hU h ho hbase₁ hbase'
      (LinearMap.ext hφ') hflat).of_rebase B hB hU hb⟩
  · -- every vertex has one edge: there is one strand
    push Not at hd
    have hfix : ∀ x, (M.rot⁻¹ * M.flip) x = x := fun x => by
      rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, hd]
    have heq : ∀ x, x = base (M.face x) := fun x =>
      ((((M.face_eq_iff _ _).1 (hbase (M.face x))).eq_of_left
        (Function.mem_fixedPoints_iff.2 (hfix _))).symm)
    have hsub : Subsingleton E := ⟨fun a b => by
      obtain ⟨x, rfl⟩ := M.edge_surjective a
      obtain ⟨y, rfl⟩ := M.edge_surjective b
      rw [M.edge_eq_iff]
      rcases hall (M.face x) with hx | hx <;> rcases hall (M.face y) with hy | hy
      · exact Or.inl (((heq y).trans (by rw [hy, ← hx])).trans (heq x).symm)
      · refine Or.inr ((heq y).trans ((congrArg base ?_).trans (heq (M.flip x)).symm))
        exact hy.trans ((hall _).resolve_left fun e => hflip x (e.trans hx.symm)).symm
      · refine Or.inr ((heq y).trans ((congrArg base ?_).trans (heq (M.flip x)).symm))
        exact hy.trans ((hall _).resolve_right fun e => hflip x (e.trans hx.symm)).symm
      · exact Or.inl (((heq y).trans (by rw [hy, ← hx])).trans (heq x).symm)⟩
    have hw : ∀ k, walk M (base k) = [base k] := fun k => by
      rw [walk, show Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base k) = 1 from
        Function.minimalPeriod_eq_one_iff_isFixedPt.2 (hfix _)]
      rfl
    exact exists_pos_isFlatAcross_of_subsingleton B hB hU hall hfg hw
      (decide_eq_true (hbase f)) (decide_eq_false fun e => hfg (e.symm.trans (hbase g))) φ₁ hφ₁0

end StringNet
