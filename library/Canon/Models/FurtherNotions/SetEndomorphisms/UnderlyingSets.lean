/-
Underlying sets of algebras over the little cubes in sets.
-/
import Canon.Lemmas.HigherCat.UpleSubspace
import Canon.Lemmas.InfinityCat.FunTensorEquivalent
import Canon.Lemmas.InfinityCat.SectionKan.FreeInitial
import Canon.Lemmas.InfinityCat.SectionsFunctor.Comparison
import Canon.Models.FurtherTheory.SetCentres.CentresExist

/-!
# Equivalences of algebras in sets as maps of sets

## Main definitions and results

* `FurtherNotions.SetEndomorphisms.underlyingSets`: the underlying sets of algebras over the little
  cubes, as a functor of their equivalences.
* `FurtherNotions.SetEndomorphisms.exists_mapAt_ne`: an equivalence of an algebra with itself that is
  not the identity of its set.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  ChainFactorization FactorizationHomology FurtherTheory FurtherTheory.SetCentres

noncomputable section

namespace FurtherNotions.SetEndomorphisms

universe u

/-- A degenerate loop is constant. -/
theorem eq_id_of_degenerate {X : SSet.{u}} {a b : X _⦋0⦌} (e : Edge a a) (h : e.edge = X.σ 0 b) :
    e = Edge.id a := by
  have hb : b = a := (δ_comp_σ_succ_apply (S := X) 0 b).symm.trans
    ((congrArg (X.δ 1) h.symm).trans e.src_eq)
  exact Edge.ext (h.trans (congrArg (X.σ 0) hb))

section

variable {T : SSet.{1}}

/-- The set at a vertex of a family of sets. -/
abbrev setAt (G : T ⟶ nerve Type) (t : T _⦋0⦌) : Type := nerveEquiv (G.app _ t)

/-- The map of sets at an edge. -/
abbrev mapAt (G : T ⟶ nerve Type) {t t' : T _⦋0⦌} (e : Edge t t') (x : setAt G t) : setAt G t' :=
  nerve.homEquiv (e.map G) x

end

/-- The underlying sets of the algebras over the little cubes in sets, as a functor of equivalences
of algebras: the values at one cube. -/
def underlyingSets (n : ℕ) :
    (core (FunTensor (cubeFamilies.proj.{1} n) TypeProd.proj : SSet.{1}) : SSet.{1}) ⟶ nerve Type :=
  (core _).ι ≫ (FunTensor (cubeFamilies.proj.{1} n) TypeProd.proj).ι ≫
    evalVertex _ (cubesVertex fun _ : Fin 1 => 1) ≫ nerveMap total

/-- An involution of the set of an algebra over the unions of points that fixes the base point
extends to a natural equivalence of the algebra with itself. -/
theorem exists_transformation_of_involutive {β : nerve (RectFam.{1} 0) ⟶ nerve TypeProd}
    (h : IsFamilyAlgebra β) (t : (Δ[0] : SSet.{1}) _⦋0⦌)
    {u : total.obj ((functorOfNerveMap β).obj onePoint) ⟶
      total.obj ((functorOfNerveMap β).obj onePoint)} (hu : u ≫ u = 𝟙 _)
    (hb : ∀ (f : noPoint ⟶ onePoint) (x x'), u (total.map ((functorOfNerveMap β).map f) x) =
      total.map ((functorOfNerveMap β).map f) x') :
    ∃ H : (Δ[0] ⊗ nerve (RectFam.{1} 0)) ⊗ Δ[1] ⟶ nerve TypeProd,
      ∃ (h₀ : ι₀ ≫ H = snd _ _ ≫ β) (h₁ : ι₁ ≫ H = snd _ _ ≫ β),
        H ≫ TypeProd.proj = fst _ _ ≫ (snd _ _ ≫ β) ≫ TypeProd.proj ∧
          IsInvertibleTransformation H ∧
            total.map (nerve.homEquiv (componentEdge H h₀ h₁ (t, nerveEquiv.symm onePoint))) = u := by
  obtain ⟨H, h₀, h₁, hH, θ, hθ, hc⟩ := exists_cylinder_of_point h.snd_over h.snd_over
    (fun _ _ _ f hf => h.coCartesian f hf) (fun _ _ _ f hf => h.coCartesian f hf) h.detects
    (fun _ => u) (fun {t t'} e => by
      obtain rfl : t = t' := stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
      obtain rfl : e = Edge.id t := Edge.ext (stdSimplex.objEquiv.injective (Subsingleton.elim _ _))
      have hid : total.map ((sliceMap (snd Δ[0] _ ≫ β) (Edge.id t)).app onePoint) = 𝟙 _ :=
        (congrArg (fun φ => total.map (φ.app onePoint)) (sliceMap_id _ t)).trans (total.map_id _)
      exact (congrArg (· ≫ u) hid).trans ((Category.id_comp u).trans
        ((Category.comp_id u).symm.trans (congrArg (u ≫ ·) hid.symm)))) fun _ => hb
  refine ⟨H, h₀, h₁, hH, isInvertibleTransformation_of_isIso h₀ h₁ fun x => ?_,
    (hc t onePoint).trans (hθ t)⟩
  obtain ⟨t, k⟩ := x
  obtain ⟨K, rfl⟩ := nerveEquiv.symm.surjective k
  have sΦ := isSegal_slice h.snd_over (rectCoCartesian 0) t fun _ hf => h.coCartesian _ hf
  obtain ⟨i, hi⟩ := index_componentEdge h₀ h₁ hH (t, nerveEquiv.symm K)
  have key : nerve.homEquiv (componentEdge H h₀ h₁ (t, nerveEquiv.symm K)) ≫
      nerve.homEquiv (componentEdge H h₀ h₁ (t, nerveEquiv.symm K)) = 𝟙 _ := by
    refine hom_ext_total (nonempty_mem h.snd_over t K) ?_ ?_
    · exact (TypeProd.index.map_comp _ _).trans ((congrArg₂ (· ≫ ·) hi hi).trans
        ((eqToHom_trans i i).trans (TypeProd.index.map_id _).symm))
    · refine (total.map_comp _ _).trans ((congrArg₂ (· ≫ ·) (hc t K) (hc t K)).trans ?_)
      have e : θ t ≫ θ t = 𝟙 _ := hom_ext_of_point sΦ sΦ
        ((congrArg₂ (· ≫ ·) (hθ t) (hθ t)).trans hu)
      exact (congrArg (fun τ => τ.app K) e).trans (total.map_id _).symm
  exact ⟨_, key, key⟩

/-- There is an equivalence of an algebra over the little `0`-cubes in sets with itself that is not
the identity of its set. -/
theorem exists_mapAt_ne :
    ∃ (B : (core (FunTensor (cubeFamilies.proj.{1} 0) TypeProd.proj : SSet.{1}) : SSet.{1}) _⦋0⦌)
      (e : Edge B B) (x : setAt (underlyingSets 0) B), mapAt (underlyingSets 0) e x ≠ x := by
  have := isIso_rectNerve_zero.{1}
  have : InnerFibration TypeProd.proj := TypeProd.isCoCartesianFibration_proj.1
  obtain ⟨B, F, hF⟩ := exists_standardAction (Fin 3)
  have hB : familyAlgebra B = moduleInclusion _ ≫ endPairing (Fin 3) :=
    (moduleInclusion_pairing F).symm.trans (congrArg (moduleInclusion _ ≫ ·) hF)
  obtain ⟨a⟩ : Nonempty (algebraSet B ≃ Fin 3) := (congrArg (fun β => Nonempty
    (total.obj ((functorOfNerveMap β).obj onePoint) ≃ Fin 3)) hB).mpr
      ⟨Equiv.ofBijective elementAt bijective_elementAt⟩
  have h3 : ∀ k : Fin 3, k ≠ k + 1 ∧ k ≠ k + 2 ∧ k + 1 ≠ k + 2 := by decide
  classical
  let x := a.symm (a 0 + 1)
  let y := a.symm (a 0 + 2)
  have h0 : Equiv.swap x y 0 = 0 := Equiv.swap_apply_of_ne_of_ne
    (fun h => (h3 (a 0)).1 ((congrArg a h).trans (a.apply_symm_apply _)))
    fun h => (h3 (a 0)).2.1 ((congrArg a h).trans (a.apply_symm_apply _))
  let t : (Δ[0] : SSet.{1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  obtain ⟨H, h₀, h₁, hH, hi, hc⟩ := exists_transformation_of_involutive
    (isFamilyAlgebra_familyAlgebra B) t (u := ↾Equiv.swap x y)
    (by ext z; exact Equiv.swap_apply_self x y z)
    fun f z z' => (congrArg (Equiv.swap x y) (map_unit_eq B f z)).trans
      (h0.trans (map_unit_eq B f z').symm)
  let r : (cubeFamilies.{1} 0 : SSet.{1}) ⟶ Δ[0] ⊗ nerve (RectFam.{1} 0) :=
    lift (SSet.const t) (inv (rectNerve.{1} 0))
  have hr : r ≫ snd _ _ ≫ familyAlgebra B = (homVertexEquiv _ (nerve TypeProd)).symm B.1 := by
    rw [lift_snd_assoc, IsIso.inv_hom_id_assoc]
  obtain ⟨e, he, hie⟩ := exists_edge_funTensor_of_transformation (x := B) (y := B)
    (H := r ▷ Δ[1] ≫ H) (by rw [ι₀_comp_assoc, h₀, hr]) (by rw [ι₁_comp_assoc, h₁, hr])
    (by rw [Category.assoc, hH, whiskerRight_fst_assoc, ← hr]; simp only [Category.assoc])
    fun k => isInvertibleEdge_of_edge_eq (congrArg yonedaEquiv
      (by rw [lift_whiskerRight_assoc, const_comp])) (hi (r.app _ k))
  let e' : Edge (X := (core (FunTensor (cubeFamilies.proj.{1} 0) TypeProd.proj : SSet.{1}) :
      SSet.{1})) ⟨B, HigherCat.vertex_mem_core _ _⟩ ⟨B, HigherCat.vertex_mem_core _ _⟩ :=
    Edge.mk ⟨e.edge, mem_core_of_isInvertibleEdge e hie⟩ (Subtype.ext e.src_eq)
      (Subtype.ext e.tgt_eq)
  refine ⟨_, e', ?_⟩
  by_contra! hx
  let w := componentEdge H h₀ h₁ (t, nerveEquiv.symm onePoint)
  have hv : (rectNerve.{1} 0).app (op ⦋0⦌) (nerveEquiv.symm onePoint) =
      cubesVertex fun _ : Fin 1 => 1 := rfl
  have hr' : r.app _ (cubesVertex fun _ : Fin 1 => 1) = (t, nerveEquiv.symm onePoint) := by
    refine Prod.ext (stdSimplex.objEquiv.injective (Subsingleton.elim _ _)) ?_
    rw [← hv]
    exact ConcreteCategory.congr_hom
      (congr_app (IsIso.hom_inv_id (rectNerve.{1} 0)) (op ⦋0⦌)) (nerveEquiv.symm onePoint)
  have h₂ : (w.map (nerveMap total)).edge = (e'.map (underlyingSets 0)).edge := by
    change _ = (nerveMap total).app _ ((evalVertex _ _).app _ e.edge.1)
    rw [he, ← SSet.yonedaEquiv_comp, SectionKan.comp_evalVertex, MonoidalClosed.uncurry_curry,
      lift_whiskerRight_assoc, const_comp, hr']
    exact (congrArg ((nerveMap total).app _) (component_eq_app_σ H _)).symm
  have h₃ := edge_eq_of_homEquiv (e'.map (underlyingSets 0)) rfl (by ext x; exact hx x)
  have h₄ := (homEquiv_map_nerveMap total w).symm.trans ((congrArg nerve.homEquiv
    (eq_id_of_degenerate (w.map (nerveMap total)) (h₂.trans h₃))).trans (nerve.homEquiv_id _))
  have h₅ : Equiv.swap x y x = x := ConcreteCategory.congr_hom (hc.symm.trans h₄) x
  rw [Equiv.swap_apply_left] at h₅
  exact (h3 (a 0)).2.2 (a.symm.injective h₅.symm)

end FurtherNotions.SetEndomorphisms

end
