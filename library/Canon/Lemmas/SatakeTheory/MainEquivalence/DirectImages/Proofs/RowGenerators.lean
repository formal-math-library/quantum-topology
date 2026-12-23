import Canon.Lemmas.InvariantTheory.Comodule.RowProjection
import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.Proofs.DiagramImages

/-!
# Generators of the rows on charts

A linearly reductive group acts on the direct image of an affine scheme.  On a smooth chart the
sections of the direct image are functions on a coproduct, on which the group acts, too.  If the
rows of functions that transform by a comatrix are finitely generated over the functions on the
chart, then so are the sections of the corresponding summand of a power of the direct image.

## Main results

* `SatakeTheory.MainEquivalence.ChartValues.value_operator`: the operators on functions.
* `SatakeTheory.MainEquivalence.ChartValues.exists_generators`: the rows are finitely generated.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet TensorProduct HopfAlgebra DerivedGeometry
  InfinityCat SatakeTheory.CoarseFunctor DerivedGeometry.Prestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {J : Type (u + 1)} [Category.{u} J]
  {α : J ⥤ CommAlgCat.{u} k} {S Y : Prestack k}
  {Φ : Over.mk (nerveMap α ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ Y.obj} {R : CommAlgCat.{u} k}
  {Ψ : Over.mk (nerveMap (StructuredArrow.proj R α ⋙ α) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (prod S Y).obj}
  {D : ∀ z : (prod S Y).points _⦋0⦌, DirectImage (pointSlice.toBase (prod S Y) z)}
  {hΨ : Ψ.left ≫ Hom.points (prod.snd S Y) = nerveMap (StructuredArrow.proj R α) ≫ Φ.left}
  {y : Y.points _⦋0⦌} (V : ChartValues D hΨ y)

theorem ChartSections.map_add {M M' : StableHomotopy (isStableCategory_qcoh (prod S Y))}
    (s s' : ChartSections y M) (f : M ⟶ M') :
    ChartSections.map (s + s') f = s.map f + s'.map f :=
  Preadditive.add_comp _ _ _ _ _ _

theorem ChartValues.value_smul (N : StructuredArrow R α) {W : J} (u : N.right ⟶ W)
    (v : V.base ⟶ W) (c : k) (s : ChartSections y ((diagramImages Ψ D).obj N)) :
    V.value N u v (c • s) = c • V.value N u v s := by
  have h := V.value_scalar N u v s (algebraMap k _ c)
  rw [AlgHom.commutes, AlgHom.commutes, ← Algebra.smul_def] at h
  rw [← h, Algebra.algebraMap_eq_smul_one]
  refine congrArg (V.value N u v) ?_
  change c • s = s ≫ (hoPull _).map (c • 𝟙 ((diagramImages Ψ D).obj N))
  rw [Functor.map_smul, Linear.comp_smul, CategoryTheory.Functor.map_id, Category.comp_id]

/-- **The operators of an action on the sections** of a direct image: if the values of the image
under `e` are given by a coaction `σ`, then the operator of a functional applies it to `σ`. -/
theorem ChartValues.value_operator {A : Type u} [CommRing A] [Algebra k A]
    {N N₂ : StructuredArrow R α} {c e : N ⟶ N₂} {i : A →ₐ[k] α.obj N₂.right} {W W₂ : J}
    {u : N.right ⟶ W} {v : V.base ⟶ W} (h : IsColimit (BinaryCofan.mk u v)) {m n : W ⟶ W₂}
    {a : N₂.right ⟶ W₂} (h₂ : IsColimit (BinaryCofan.mk a (v ≫ m))) (hc : c.right ≫ a = u ≫ m)
    (he : e.right ≫ a = u ≫ n) (hv : v ≫ n = v ≫ m) {σ : α.obj W →ₗ[k] α.obj W ⊗[k] A}
    {μ : α.obj W ⊗[k] A →+ α.obj W₂}
    (hμ : ∀ x z, μ (x ⊗ₜ z) = (α.map a).hom (i z) * (α.map m).hom x)
    (hσ : ∀ x, μ (σ x) = (α.map n).hom x)
    {ξ : A →ₗ[k] k} {κ : (diagramImages Ψ D).obj N₂ ⟶ (diagramImages Ψ D).obj N}
    (hκ : ∀ x, (diagramImages Ψ D).map c ≫ (diagramScalar D hΨ N₂ (i x)).asHom ≫ κ = ξ x • 𝟙 _)
    (s : ChartSections y ((diagramImages Ψ D).obj N)) :
    V.value N u v (s.map ((diagramImages Ψ D).map e ≫ κ)) =
      TensorProduct.rid k _ (ξ.lTensor _ (σ (V.value N u v s))) := by
  have key (z : α.obj W ⊗[k] A) : ∃ t : ChartSections y ((diagramImages Ψ D).obj N₂),
      V.value N₂ a (v ≫ m) t = μ z ∧
        V.value N u v (t.map κ) = TensorProduct.rid k _ (ξ.lTensor _ z) := by
    induction z with
    | zero => exact ⟨0, by simp, by simp [ChartSections.map]⟩
    | add z z' hz hz' =>
      obtain ⟨t, ht, ht'⟩ := hz
      obtain ⟨t', h₁, h₁'⟩ := hz'
      exact ⟨t + t', by rw [map_add, ht, h₁, map_add], by
        rw [ChartSections.map_add, map_add, ht', h₁', map_add, map_add]⟩
    | tmul w x =>
      obtain ⟨s, rfl⟩ := (V.bijective_value N h).2 w
      refine ⟨(s.map ((diagramImages Ψ D).map c)).map (diagramScalar D hΨ N₂ (i x)).asHom, ?_, ?_⟩
      · rw [V.value_scalar, V.value_map, hc, V.value_comp, hμ]
      · rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, ← V.value_smul]
        refine congrArg (V.value N u v) ?_
        have h := congrArg (hoPull (chartMap S y)).map (hκ x)
        rw [Functor.map_smul, Functor.map_comp, Functor.map_comp,
          CategoryTheory.Functor.map_id] at h
        simp only [ChartSections.map, Category.assoc, h]
        simp
  obtain ⟨t, ht, ht'⟩ := key (σ (V.value N u v s))
  have hs : s.map ((diagramImages Ψ D).map e) = t := (V.bijective_value N₂ h₂).1 (by
    refine Eq.trans ?_ ((hσ _).symm.trans ht.symm)
    rw [V.value_map, he, ← hv, V.value_comp])
  rw [← ht', ← hs]
  exact congrArg (V.value N u v) (by simp [ChartSections.map])

/-- **The rows on a chart are generated** by finitely many ones if this is true for their values. -/
theorem ChartValues.exists_generators {A : Type u} [CommRing A] [HopfAlgebra k A]
    {N : StructuredArrow R α} {W : J} {u : N.right ⟶ W} {v : V.base ⟶ W}
    (h : IsColimit (BinaryCofan.mk u v)) (ρ : RightComodule k A (α.obj W))
    {T : (A →ₗ[k] k) →ₗ[k] ((diagramImages Ψ D).obj N ⟶ (diagramImages Ψ D).obj N)}
    (hT : ∀ ξ s, V.value N u v (ChartSections.map s (T ξ)) =
      TensorProduct.rid k _ (ξ.lTensor _ (ρ.coact (V.value N u v s))))
    {μ : A →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ) {n : ℕ} {c : Fin n → Fin n → A}
    (hc : FDComod.IsComatrix (k := k) c) {E : StableHomotopy (isStableCategory_qcoh (prod S Y))}
    {ι : E ⟶ ⨁ fun _ : Fin n => (diagramImages Ψ D).obj N}
    {π : (⨁ fun _ : Fin n => (diagramImages Ψ D).obj N) ⟶ E} (hE : ι ≫ π = 𝟙 E)
    (hE' : ∀ i j, biproduct.ι _ i ≫ π ≫ ι ≫ biproduct.π _ j = T (rowCoefficient μ c i j))
    {p : ℕ} {e : Fin p → Fin n → α.obj W} (he : ∀ l j, ρ.coact (e l j) = ∑ i, e l i ⊗ₜ c i j)
    (he' : ∀ z : Fin n → α.obj W, (∀ j, ρ.coact (z j) = ∑ i, z i ⊗ₜ c i j) →
      ∃ r : Fin p → R ⊗[k] α.obj V.base, ∀ j, z j = ∑ l, Algebra.TensorProduct.productMap
        ((α.map u).hom.comp N.hom.hom) (α.map v).hom (r l) * e l j) :
    ∃ s : Fin p → ChartSections y E, ∀ t : ChartSections y E,
      ∃ f : Fin p → End (unitObject (prod S (pointSlice Y y))), t = ∑ l, f l ≫ s l := by
  let X := (diagramImages Ψ D).obj N
  let L := V.value N u v
  have hL : Function.Bijective L := V.bijective_value N h
  obtain ⟨P, hP, hP', hP''⟩ := exists_rowProjection hμ hc ρ
  have hmap {M M' M'' : StableHomotopy (isStableCategory_qcoh (prod S Y))} (s : ChartSections y M)
      (f : M ⟶ M') (g : M' ⟶ M'') : s.map (f ≫ g) = (s.map f).map g := by
    simp [ChartSections.map]
  have hsum {κ : Type} [Fintype κ] {M M' : StableHomotopy (isStableCategory_qcoh (prod S Y))}
      (s : ChartSections y M) (f : κ → (M ⟶ M')) : s.map (∑ i, f i) = ∑ i, s.map (f i) := by
    simp [ChartSections.map, Functor.map_sum, Preadditive.comp_sum]
  have hsum' {κ : Type} [Fintype κ] {M M' : StableHomotopy (isStableCategory_qcoh (prod S Y))}
      (s : κ → ChartSections y M) (f : M ⟶ M') :
      ChartSections.map (∑ i, s i) f = ∑ i, (s i).map f := by
    simp [ChartSections.map, Preadditive.sum_comp]
  -- the values of a section form a row
  let z (t : ChartSections y E) (j : Fin n) : α.obj W := L (t.map (ι ≫ biproduct.π _ j))
  have hz (t) : P (z t) = z t := funext fun j => by
    have h₁ : ι ≫ biproduct.π (fun _ : Fin n => X) j =
        ∑ i, (ι ≫ biproduct.π _ i) ≫ T (rowCoefficient μ c i j) := by
      have h₂ : ι ≫ biproduct.π (fun _ : Fin n => X) j =
          ι ≫ 𝟙 _ ≫ π ≫ ι ≫ biproduct.π (fun _ : Fin n => X) j := by
        rw [Category.id_comp, reassoc_of% hE]
      rw [h₂, ← biproduct.total, Preadditive.sum_comp, Preadditive.comp_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← hE']; simp only [Category.assoc]; rfl
    rw [hP]
    change _ = L (t.map (ι ≫ biproduct.π _ j))
    rw [h₁, hsum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hmap]; exact (hT _ _).symm
  -- sections with given rows of values
  have hs (z₀ : Fin n → α.obj W) (h₀ : ∀ j, ρ.coact (z₀ j) = ∑ i, z₀ i ⊗ₜ c i j) :
      ∃ s : ChartSections y E, z s = z₀ := by
    choose t ht using fun j => hL.2 (z₀ j)
    refine ⟨∑ i, (t i).map (biproduct.ι (fun _ : Fin n => X) i ≫ π), funext fun j => ?_⟩
    change L (ChartSections.map _ _) = _
    rw [hsum', map_sum, ← congrFun (hP'' z₀ h₀) j, hP]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hmap, Category.assoc, hE', ← ht]
    exact hT _ _
  have hinj {t t' : ChartSections y E} (h : z t = z t') : t = t' := by
    have h₁ (t : ChartSections y E) :
        t = ∑ i, (t.map (ι ≫ biproduct.π _ i)).map (biproduct.ι (fun _ : Fin n => X) i ≫ π) := by
      have h₂ : 𝟙 E = ∑ i, (ι ≫ biproduct.π _ i) ≫ biproduct.ι (fun _ : Fin n => X) i ≫ π := by
        have h₃ : 𝟙 E = ι ≫ 𝟙 _ ≫ π := by rw [Category.id_comp, hE]
        rw [h₃, ← biproduct.total, Preadditive.sum_comp, Preadditive.comp_sum]
        simp only [Category.assoc]
        rfl
      simp_rw [← hmap, ← hsum, ← h₂]
      simp [ChartSections.map]
    rw [h₁ t, h₁ t']
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (ChartSections.map · _) (hL.1 (congrFun h i))
  choose s hs using fun l => hs (e l) (he l)
  have hf (r : R ⊗[k] α.obj V.base) : ∃ f : End (unitObject (prod S (pointSlice Y y))), ∀ s,
      L (f ≫ s) = Algebra.TensorProduct.productMap ((α.map u).hom.comp N.hom.hom) (α.map v).hom r *
        L s := by
    induction r with
    | zero => exact ⟨0, fun s => by simp⟩
    | add r r' h h' =>
      obtain ⟨f, hf⟩ := h
      obtain ⟨f', hf'⟩ := h'
      exact ⟨f + f', fun s => by
        rw [map_add, add_mul, ← hf, ← hf', ← map_add]
        exact congrArg L (Preadditive.add_comp _ _ _ _ _ _)⟩
    | tmul r a =>
      obtain ⟨f, hf⟩ := V.exists_multiple r a
      exact ⟨f, fun s => hf N u v s⟩
  choose f hf using hf
  refine ⟨s, fun t => ?_⟩
  obtain ⟨r, hr⟩ := he' (z t) fun j => by rw [← hz]; exact hP' _ _
  refine ⟨fun l => f (r l), hinj (funext fun j => (hr j).trans ?_)⟩
  change _ = L (ChartSections.map _ _)
  rw [hsum', map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← hs l, ← hf]
  exact congrArg L (Category.assoc _ _ _).symm

end SatakeTheory.MainEquivalence
