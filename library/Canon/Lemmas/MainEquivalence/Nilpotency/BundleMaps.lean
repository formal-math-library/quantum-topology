import Canon.Lemmas.LanglandsSpectral.LS.Nilp.InducedTorsors
import Canon.Lemmas.MainEquivalence.ParabolicComodules.WeightFiltration
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.FramedModules

/-!
# Natural maps of bundles of representations

A representation of an affine group gives a vector bundle on the base of each torsor.  Every map of
the bundles of two representations that is natural in the torsor comes from a map of the
representations: a torsor is trivial over itself.  The same holds for a representation of a second
group, on the torsors induced along a homomorphism.

## Main results

* `SatakeTheory.MainEquivalence.exists_hom_of_torsorColumns`: the map of representations.
* `SatakeTheory.MainEquivalence.exists_hom_of_columns`: that for a second group.
* `SatakeTheory.MainEquivalence.map_torsorColumns_eq_zero`: sections with positive weights go to zero
  when the second representation has no positive weights.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.TrivialTorsors HopfAlgebra LanglandsSpectral
  SatakeTheory.CoarseFunctor MainEquivalence RightComodule WithConv
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

section Natural

variable {k K : Type u} [Field k] [CommRing K] [HopfAlgebra k K] {n m : ℕ}
  {c : Fin n → Fin n → K} {c' : Fin m → Fin m → K}

/-- A torsor is trivial over itself, and its sections get their values as coordinates. -/
theorem toTrivial_row {B : Type u} [CommRing B] [Algebra k B] {U : AffineTorsor k K B}
    (y : U.rows c) (l : Fin n) : (U.toTrivial (AlgHom.id k U.A)).toAlgHom (y.1 l) =
      ∑ i, algebraMap U.A (AffineTorsor.trivial k K U.A).A (y.1 i) *
        (AffineTorsor.trivialisation k K U.A).toAlgHom (c i l) := by
  have h := (IsAlgebraCoaction.mem_equivariantRows _ _).1 y.2 l
  refine (IsAlgebraCoaction.act_apply _ _ _ _).trans ?_
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun i _ => Algebra.TensorProduct.lift_tmul _ _ _ _ _

variable (k K) in
/-- The group as a torsor. -/
abbrev groupTorsor : LocallyTrivialTorsor k K :=
  ⟨.of k k, AffineTorsor.unit k K, k, inferInstance, inferInstance, AlgHom.id k k,
    RingHom.Etale.of_bijective Function.bijective_id,
    RingHom.FaithfullyFlat.of_bijective Function.bijective_id, AffineTorsor.unit k K,
    ⟨AffineTorsor.Hom.id _⟩, ⟨⟨AlgHom.id k K, (AffineTorsor.Hom.id _).isEquivariant,
      fun _ => rfl⟩⟩⟩

/-- **Natural maps of the bundles of two representations** are constant matrices, and these are maps
of the representations. -/
theorem exists_matrix_of_natural (hc : FDComod.IsComatrix (k := k) c)
    (hc' : FDComod.IsComatrix (k := k) c')
    (F : ∀ T : LocallyTrivialTorsor k K, T.torsor.rows c →ₗ[T.base] T.torsor.rows c')
    (hF : ∀ {T T' : LocallyTrivialTorsor k K} (f : T ⟶ T') (y : T.torsor.rows c),
      F T' (f.map.mapRows y) = f.map.mapRows (F T y)) :
    ∃ g : Fin m → Fin n → k, (∀ (T : LocallyTrivialTorsor k K) (y : T.torsor.rows c) j,
        (F T y).1 j = ∑ i, g j i • y.1 i) ∧
      ∀ i j, ∑ l, g j l • c i l = ∑ l, g l i • c' l j := by
  let w (i : Fin n) : (groupTorsor k K).torsor.rows c :=
    ⟨c i, (IsAlgebraCoaction.mem_equivariantRows _ _).2 fun j => hc.1 i j⟩
  let g (j : Fin m) (i : Fin n) : k := Coalgebra.counit (R := k) (A := K) ((F _ (w i)).1 j)
  have hg (i : Fin n) (j : Fin m) : (F _ (w i)).1 j = ∑ l, g l i • c' l j := by
    have h := congrArg (TensorProduct.lid k K) (Coalgebra.rTensor_counit_comul (R := k) (A := K)
      ((F _ (w i)).1 j))
    rw [show Coalgebra.comul (R := k) (A := K) ((F _ (w i)).1 j) = _ from
      (IsAlgebraCoaction.mem_equivariantRows _ _).1 (F _ (w i)).2 j] at h
    simpa using h.symm
  have key (T : LocallyTrivialTorsor k K) (y : T.torsor.rows c) (j : Fin m) :
      (F T y).1 j = ∑ i, g j i • y.1 i := by
    let W := (torsorClassifyingFunctor k K).obj ((ofBase k K).obj (CommAlgCat.of k T.torsor.A))
    let τ := AffineTorsor.trivialisation k K T.torsor.A
    let ι := algebraMap T.torsor.A (AffineTorsor.trivial k K T.torsor.A).A
    let ε : groupTorsor k K ⟶ W := ⟨CommAlgCat.ofHom (Algebra.ofId k _), τ⟩
    have h₁ : (tautologicalMap T).map.mapRows y =
        ∑ i, (show W.base from y.1 i) • ε.map.mapRows (w i) := by
      refine Subtype.ext (funext fun l => (toTrivial_row y l).trans ?_)
      rw [Submodule.coe_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => (Algebra.smul_def _ _).symm
    have h₂ (l : Fin m) : ∑ j, ι ((F T y).1 j) * τ.toAlgHom (c' j l) =
        ∑ j, ι (∑ i, g j i • y.1 i) * τ.toAlgHom (c' j l) := by
      refine (toTrivial_row (F T y) l).symm.trans ?_
      have h := congrArg (fun v : W.torsor.rows c' => v.1 l) ((hF (tautologicalMap T) y).symm.trans
        ((congrArg (F W) h₁).trans (map_sum (F W) _ _)))
      have e (i : Fin n) : (F W ((show W.base from y.1 i) • ε.map.mapRows (w i))).1 l =
          ι (y.1 i) * ∑ j, g j i • τ.toAlgHom (c' j l) := by
        rw [map_smul, hF]
        refine (Algebra.smul_def (R := T.torsor.A) (A := (AffineTorsor.trivial k K T.torsor.A).A)
          _ _).trans (congrArg (ι (y.1 i) * ·) ?_)
        refine (congrArg τ.toAlgHom (hg i l)).trans ?_
        simp only [map_sum, map_smul]
      rw [Submodule.coe_sum, Finset.sum_apply] at h
      refine h.trans ((Finset.sum_congr rfl fun i _ => e i).trans ?_)
      simp only [map_sum, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show ι (g j i • y.1 i) = g j i • ι (y.1 i) from
        map_smul (AffineTorsor.trivial k K T.torsor.A).baseMap _ _, mul_smul_comm, smul_mul_assoc]
    have h₃ (a : Fin m → T.torsor.A) : ι (a j) =
        ∑ l, (∑ i, ι (a i) * τ.toAlgHom (c' i l)) * τ.toAlgHom (antipode k (c' l j)) := by
      simp only [Finset.sum_mul, mul_assoc, ← map_mul]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, ← map_sum, hc'.sum_mul_antipode, apply_ite τ.toAlgHom, map_one,
        map_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    refine (AffineTorsor.trivial k K T.torsor.A).injective_baseMap ?_
    refine (h₃ _).trans (Eq.trans ?_ (h₃ fun j => ∑ i, g j i • y.1 i).symm)
    exact Finset.sum_congr rfl fun l _ => congrArg (· * _) (h₂ l)
  exact ⟨g, key, fun i j => (key _ (w i) j).symm.trans (hg i j)⟩

end Natural

section Matrices

variable {k K : Type u} [Field k] [CommRing K] [HopfAlgebra k K] {V M : FDComod.{u, u} k K}
  {n m : ℕ} (b : Module.Basis (Fin n) k V) (b' : Module.Basis (Fin m) k M)

/-- **A matrix that commutes with the coefficients** of two representations is a map of these. -/
theorem exists_hom_of_matrix {g : Fin m → Fin n → k}
    (hg : ∀ i j, ∑ l, g j l • antipode k (V.coeff b l i) =
      ∑ l, g l i • antipode k (M.coeff b' j l)) :
    ∃ γ : V ⟶ M, ∀ (A : Type u) [CommRing A] [Algebra k A] (y : Fin n → A),
      ∑ j, (∑ i, g j i • y i) ⊗ₜ[k] b' j =
        (FDComod.Hom.toLinearMap γ).lTensor A (∑ i, y i ⊗ₜ[k] b i) := by
  have hr (i : Fin n) (l : Fin m) :
      ∑ j, g j i • M.coeff b' l j = ∑ j, g l j • V.coeff b j i := by
    let A : Matrix (Fin m) (Fin n) K := .of fun j i => algebraMap k K (g j i)
    let C : Matrix (Fin n) (Fin n) K := .of fun j i => V.coeff b j i
    let S : Matrix (Fin n) (Fin n) K := .of fun j i => antipode k (V.coeff b j i)
    let C' : Matrix (Fin m) (Fin m) K := .of fun j i => M.coeff b' j i
    let S' : Matrix (Fin m) (Fin m) K := .of fun j i => antipode k (M.coeff b' j i)
    have h₁ : A * S = S' * A := Matrix.ext fun j i => by
      simpa [A, S, S', Matrix.mul_apply, Algebra.smul_def, mul_comm] using hg i j
    have h₂ : S * C = 1 := Matrix.ext fun j i => by
      simp [S, C, Matrix.mul_apply, Matrix.one_apply, (V.isComatrix_coeff b).sum_antipode_mul]
    have h₃ : C' * S' = 1 := Matrix.ext fun j i => by
      simp [C', S', Matrix.mul_apply, Matrix.one_apply, (M.isComatrix_coeff b').sum_mul_antipode]
    have h : C' * A = A * C := by
      rw [← Matrix.mul_one (C' * A), ← h₂, Matrix.mul_assoc C', ← Matrix.mul_assoc A, h₁,
        Matrix.mul_assoc S', ← Matrix.mul_assoc C', h₃, Matrix.one_mul]
    simpa [A, C, C', Matrix.mul_apply, Algebra.smul_def, mul_comm] using congr($h l i)
  let γ : V →ₗ[k] M := b.constr k fun i => ∑ j, g j i • b' j
  have hb (i : Fin n) : γ (b i) = ∑ j, g j i • b' j := b.constr_basis _ _ _
  have hγ : M.coact ∘ₗ γ = γ.rTensor K ∘ₗ V.coact := b.ext fun i => by
    refine (congrArg M.coact (hb i)).trans (Eq.trans ?_
      (congrArg (γ.rTensor K) (V.coact_basis b i)).symm)
    simp only [map_sum, map_smul, M.coact_basis b', LinearMap.rTensor_tmul, hb, Finset.smul_sum,
      TensorProduct.sum_tmul, TensorProduct.smul_tmul, ← TensorProduct.tmul_smul]
    rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
    simp only [← TensorProduct.tmul_sum, hr]
  refine ⟨FDComod.ofHom γ hγ, fun A _ _ y => ?_⟩
  change _ = γ.lTensor A _
  simp only [map_sum, LinearMap.lTensor_tmul, hb, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
    TensorProduct.smul_tmul]
  exact Finset.sum_comm

/-- **Natural maps of bundles of representations** come from maps of the representations. -/
theorem exists_hom_of_torsorColumns (G : torsorColumns (V.coeff b) ⟶ torsorColumns (M.coeff b'))
    (hG : ∀ (T : LocallyTrivialTorsor k K) (r : T.base), (G.app T).ring.hom r = r) :
    ∃ g : V ⟶ M, ∀ (T : LocallyTrivialTorsor k K) (y : columnSections (V.coeff b) T.torsor)
      (z : columnSections (M.coeff b') T.torsor), (G.app T).map y = z →
        ∑ j, z.1 j ⊗ₜ[k] b' j =
          (FDComod.Hom.toLinearMap g).lTensor T.torsor.A (∑ i, y.1 i ⊗ₜ[k] b i) := by
  let G' (T : LocallyTrivialTorsor k K) : T.torsor.rows (fun i l => antipode k (V.coeff b l i))
      →ₗ[T.base] T.torsor.rows fun i l => antipode k (M.coeff b' l i) :=
    { toFun := (G.app T).map
      map_add' := map_add (G.app T).map
      map_smul' := fun r y => ((G.app T).map_smul r y).trans
        (congrArg (· • (G.app T).map y) (hG T r)) }
  obtain ⟨g, hg, hg'⟩ := exists_matrix_of_natural (V.isComatrix_coeff b).transpose_antipode
    (M.isComatrix_coeff b').transpose_antipode G' fun f y =>
      congrArg (fun t => RingModule.Hom.map t y) (G.naturality f)
  obtain ⟨γ, hγ⟩ := exists_hom_of_matrix b b' hg'
  refine ⟨γ, ?_⟩
  rintro T y _ rfl
  exact (Finset.sum_congr rfl fun j _ => congrArg (· ⊗ₜ[k] b' j) (hg T y j)).trans (hγ _ _)

end Matrices

variable {k H H' : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [Algebra.Smooth k H] [Algebra.FiniteType k H] {μ : H →ₗ[k] k}

/-- **Natural maps of bundles of representations** of two groups, on induced torsors, come from maps
of the restricted representation. -/
theorem exists_hom_of_columns (hμ : IsNormalizedIntegral μ) (π : H →ₐc[k] H')
    {V : FDComod.{u, u} k H} {n : ℕ} (b : Module.Basis (Fin n) k V) {M : FDComod.{u, u} k H'}
    {m : ℕ} (b' : Module.Basis (Fin m) k M)
    (G : inducedFunctor π hμ ⋙ torsorColumns (V.coeff b) ⟶ torsorColumns (M.coeff b'))
    (hG : ∀ (T : LocallyTrivialTorsor k H') (r : T.base), (G.app T).ring.hom r = r) :
    ∃ g : V.restrict π.toCoalgHom ⟶ M, ∀ (T : LocallyTrivialTorsor k H')
      (y : columnSections (V.coeff b) (inducedTorsor π hμ T).torsor)
      (z : columnSections (M.coeff b') T.torsor), (G.app T).map y = z →
        ∑ j, z.1 j ⊗ₜ[k] b' j = (FDComod.Hom.toLinearMap g).lTensor T.torsor.A
          (∑ i, (inducedAlong π hμ T).toAlgHom (y.1 i) ⊗ₜ[k] b i) := by
  let c (i l : Fin n) : H := antipode k (V.coeff b l i)
  have hc : FDComod.IsComatrix (k := k) c := (V.isComatrix_coeff b).transpose_antipode
  let ρ (T : LocallyTrivialTorsor k H') := LinearEquiv.ofBijective
    ((inducedAlong π hμ T).mapRows (c := c)) ((inducedAlong π hμ T).bijective_mapRows hc)
  let U (T : LocallyTrivialTorsor k H') : AffineTorsor k H T.base := (inducedTorsor π hμ T).torsor
  let G' (T : LocallyTrivialTorsor k H') : (U T).rows c →ₗ[T.base]
      T.torsor.rows fun i l => antipode k (M.coeff b' l i) :=
    { toFun := (G.app T).map
      map_add' := map_add (G.app T).map
      map_smul' := fun r y => ((G.app T).map_smul r y).trans
        (congrArg (· • (G.app T).map y) (hG T r)) }
  obtain ⟨g, hg, hg'⟩ := exists_matrix_of_natural (c := fun i l => π (c i l))
    (c' := fun i l => antipode k (M.coeff b' l i)) (isComatrix_comp π hc)
    (M.isComatrix_coeff b').transpose_antipode (fun T => G' T ∘ₗ (ρ T).symm.toLinearMap)
    fun {T T'} f y => by
      obtain ⟨x, rfl⟩ := (ρ T).surjective y
      have h : (ρ T').symm (f.map.mapRows (ρ T x)) = (inducedHom π hμ f).map.mapRows x :=
        (ρ T').symm_apply_eq.2 (Subtype.ext (funext fun l =>
          (DFunLike.congr_fun (inducedAlong_inducedHom π hμ f) (x.1 l)).symm))
      have h' := congrArg (fun t => RingModule.Hom.map t x) (G.naturality f)
      refine (congrArg (G' T') h).trans (h'.trans ?_)
      exact congrArg (fun z => f.map.mapRows (G' T z)) ((ρ T).symm_apply_apply x).symm
  have hπ (i l : Fin n) : antipode k ((V.restrict π.toCoalgHom).coeff b l i) = π (c i l) := by
    have e : (V.restrict π.toCoalgHom).coact (b i) = ∑ l, b l ⊗ₜ[k] π (V.coeff b l i) :=
      (congrArg (π.toCoalgHom.toLinearMap.lTensor V) (V.coact_basis b i)).trans (map_sum _ _ _)
    refine (congrArg (antipode k) ((congrArg (FDComod.coordTensor b H' l) e).trans ?_)).trans
      (map_antipode π _).symm
    simp [FDComod.coordTensor_basis_tmul]
  obtain ⟨γ, hγ⟩ := exists_hom_of_matrix (V := V.restrict π.toCoalgHom) b b' (g := g) fun i j =>
    (Finset.sum_congr rfl fun l _ => congrArg (g j l • ·) (hπ i l)).trans (hg' i j)
  refine ⟨γ, ?_⟩
  rintro T y _ rfl
  have e (j : Fin m) : (G' T y).1 j = ∑ i, g j i • (inducedAlong π hμ T).toAlgHom (y.1 i) :=
    (congrArg (fun z => (G' T z).1 j) ((ρ T).symm_apply_apply y).symm).trans (hg T (ρ T y) j)
  exact (Finset.sum_congr rfl fun j _ => congrArg (· ⊗ₜ[k] b' j) (e j)).trans (hγ _ _)

/-- **Natural maps of bundles kill positive weights** if their target has none. -/
theorem map_torsorColumns_eq_zero (hμ : IsNormalizedIntegral μ) (π : H →ₐc[k] H')
    (ψ : H' →ₐc[k] AddMonoidAlgebra k ℤ) {V : FDComod.{u, u} k H} {n : ℕ}
    (b : Module.Basis (Fin n) k V) {M : FDComod.{u, u} k H'} {m : ℕ} (b' : Module.Basis (Fin m) k M)
    (hM : weightsGE ψ M 1 = ⊥)
    (G : inducedFunctor π hμ ⋙ torsorColumns (V.coeff b) ⟶ torsorColumns (M.coeff b'))
    (hG : ∀ (T : LocallyTrivialTorsor k H') (r : T.base), (G.app T).ring.hom r = r)
    {T : LocallyTrivialTorsor k H'}
    (y : columnSections (V.coeff b) (inducedTorsor π hμ T).torsor)
    (hy : ∑ i, (inducedAlong π hμ T).toAlgHom (y.1 i) ⊗ₜ[k] b i ∈
      LinearMap.range ((weightsGE ψ (V.restrict π.toCoalgHom) 1).subtype.lTensor T.torsor.A)) :
    (G.app T).map y = 0 := by
  obtain ⟨g, hg⟩ := exists_hom_of_columns hμ π b b' G hG
  have h₀ : FDComod.Hom.toLinearMap g ∘ₗ (weightsGE ψ (V.restrict π.toCoalgHom) 1).subtype = 0 := by
    refine LinearMap.ext fun v => ?_
    suffices h : weightsGE ψ (V.restrict π.toCoalgHom) 1 ≤
      LinearMap.ker (FDComod.Hom.toLinearMap g) from h v.2
    refine iSup₂_le fun n hn v hv => ?_
    have h := mem_weightsGE hn (FDComod.map_mem_weightSpace ψ g hv)
    rwa [hM] at h
  obtain ⟨x, hx⟩ := hy
  have h₁ : (FDComod.Hom.toLinearMap g).lTensor T.torsor.A
      ((weightsGE ψ (V.restrict π.toCoalgHom) 1).subtype.lTensor T.torsor.A x) = 0 := by
    rw [← LinearMap.lTensor_comp_apply, h₀, LinearMap.lTensor_zero, LinearMap.zero_apply]
  have h := (hg T y _ rfl).trans ((congrArg
    ((FDComod.Hom.toLinearMap g).lTensor T.torsor.A) hx.symm).trans h₁)
  refine Subtype.ext (funext fun j => ?_)
  change _ = (0 : T.torsor.A)
  simpa [Finsupp.single_apply] using
    congrArg (fun x => TensorProduct.rid k _ ((b'.coord j).lTensor T.torsor.A x)) h

end SatakeTheory.MainEquivalence
