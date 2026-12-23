import Canon.Lemmas.MainEquivalence.Slice.MemberAtPoint
import Canon.Lemmas.MainEquivalence.Slice.ProductAlgebra
import Canon.Lemmas.SatakeTheory.RankOne.AffineGroup.Torsor.HomDerivation

/-!
# The universal member of a slice

Over the algebra `R[a, b]` with `a b = s` there is a universal member of a slice for which the
product of the coefficients is `s`.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.exists_isHorizontal`: connections extend along maps
  of families.
* `MainEquivalence.SliceBundle.exists_member`: the member with given coefficients.
* `MainEquivalence.SliceBundle.Member.existsUnique_hom`: the maps of members.
* `MainEquivalence.SliceBundle.exists_universal`: the universal member.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry ClassicalLanglands ClassicalLanglands.BunG HopfAlgebra
  TensorProduct
open ClassicalLanglands.BunG.TwoChartTorsor (FamilyConnection)
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)
open LanglandsStatement.ProjectiveLine (baseDerivation)
open SatakeTheory.CoarseFunctor.Presentation (restriction Restriction)
open SatakeTheory.RankOne.HopfAlgebra.AffineTorsor.Hom (exists_derivation)

universe u

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

namespace HopfAlgebra.AffineTorsor

variable {B B' B'' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] [CommRing B'']
  [Algebra k B''] {P : AffineTorsor k H B} {P' : AffineTorsor k H B'} {P'' : AffineTorsor k H B''}

/-- Connections restrict to each other along a map of torsors if they do so on the image of another
one. -/
theorem Hom.IsRestriction.of_image {ψ : B →ₐ[k] B'} {χ : B' →ₐ[k] B''} (f : Hom ψ P P')
    {g : Hom χ P' P''} {D : Derivation k B' B'} {D' : Derivation k B'' B''}
    {δ : Derivation k P'.A P'.A} {δ' : Derivation k P''.A P''.A} (h : P'.IsConnectionOver D δ)
    (h' : P''.IsConnectionOver D' δ') {e : B''} (hD : ∀ y, D' (χ y) = e * χ (D y))
    (hf : ∀ a, δ' (g.toAlgHom (f.toAlgHom a)) =
      algebraMap B'' P''.A e * g.toAlgHom (δ (f.toAlgHom a))) :
    g.IsRestriction e δ δ' := fun z => by
  induction z using f.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, mul_add]
  | mul y a =>
    simp only [map_mul, g.map_algebraMap, Derivation.leibniz, hf, h'.apply_algebraMap, hD,
      h.apply_algebraMap, smul_eq_mul, map_add]
    ring

/-- The combination of three derivations. -/
abbrev combination (d : SignType → Derivation k P.A P.A) (a b : B) : Derivation k P.A P.A :=
  d 0 + algebraMap B P.A a • (d 1 - d 0) + algebraMap B P.A b • (d (-1) - d 0)

/-- Combinations of connections are connections. -/
theorem isConnectionOver_combination {D : Derivation k B B} {d : SignType → Derivation k P.A P.A}
    (h : ∀ i, P.IsConnectionOver D (d i)) (a b : B) :
    P.IsConnectionOver D (combination d a b) where
  isEquivariant := by
    have e := MainEquivalence.isEquivariant_defect P.isAlgebraCoaction (φ := AlgHom.id k P.A)
      (K := 0) (by simp [RightComodule.IsEquivariant]) (by simp [RightComodule.IsEquivariant])
      (fun i => (h i).isEquivariant) (P.isTorsor.isInvariantOver a) (P.isTorsor.isInvariantOver b)
    have e' : (combination d a b).toLinearMap = -MainEquivalence.defect (AlgHom.id k P.A) 0 d
        (algebraMap B P.A a) (algebraMap B P.A b) :=
      LinearMap.ext fun x => by simp [MainEquivalence.defect_apply, Algebra.smul_def]
    rw [e', RightComodule.IsEquivariant, LinearMap.rTensor_neg, LinearMap.neg_comp,
      LinearMap.comp_neg, e]
  apply_algebraMap x := by simp [(h _).apply_algebraMap]

/-- Restrictions of combinations. -/
theorem Hom.IsRestriction.combination {ψ : B →ₐ[k] B'} {f : Hom ψ P P'} {e : B'}
    {d : SignType → Derivation k P.A P.A} {d' : SignType → Derivation k P'.A P'.A}
    (h : ∀ i, f.IsRestriction e (d i) (d' i)) (a b : B) :
    f.IsRestriction e (combination d a b) (combination d' (ψ a) (ψ b)) := fun x => by
  simp only [Derivation.add_apply, Derivation.smul_apply, Derivation.sub_apply, h _ x, map_add,
    map_sub, smul_eq_mul, map_mul, f.map_algebraMap]
  ring

end HopfAlgebra.AffineTorsor

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {C : TwoChartCurve k} {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R']
  [Algebra k R'] {E : C.CoordinateFields} {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'}
  {f : R →ₐ[k] R'}

/-- **Connections extend along maps of families.** -/
theorem Hom.exists_isHorizontal (h : Hom f T T') (K : FamilyConnection E T) :
    ∃ K' : FamilyConnection E T', h.IsHorizontal K K' := by
  obtain ⟨d₀, e₀, b₀, r₀⟩ := exists_derivation h.hom₀ K.conn₀ K.isConnection₀.isEquivariant
    K.isConnection₀.apply_algebraMap (baseDerivation R' E.D₀)
    (AdjustedConnections.baseDerivation_map E.D₀ f)
  obtain ⟨d₁, e₁, b₁, r₁⟩ := exists_derivation h.hom₁ K.conn₁ K.isConnection₁.isEquivariant
    K.isConnection₁.apply_algebraMap (baseDerivation R' E.D₁)
    (AdjustedConnections.baseDerivation_map E.D₁ f)
  obtain ⟨d, e, b, r⟩ := exists_derivation h.homOverlap K.conn K.isConnection.isEquivariant
    K.isConnection.apply_algebraMap (baseDerivation R' E.D)
    (AdjustedConnections.baseDerivation_map E.D f)
  refine ⟨⟨d₀, d₁, d, ⟨e₀, b₀⟩, ⟨e₁, b₁⟩, ⟨e, b⟩, .of_image h.hom₀ ⟨e₀, b₀⟩ ⟨e, b⟩
    (E.baseDerivation_res₀ R') fun a => ?_, .of_image h.hom₁ ⟨e₁, b₁⟩ ⟨e, b⟩
    (E.baseDerivation_res₁ R') fun a => ?_⟩, r₀, r₁⟩
  · have c (x) : h.map (T.ι₀.toAlgHom x) = T'.ι₀.toAlgHom (h.map₀ x) := DFunLike.congr_fun h.comm₀ x
    have r (x) : d (h.map x) = h.map (K.conn x) := (r x).trans (by rw [map_one, one_mul]; rfl)
    have r₀ (x) : d₀ (h.map₀ x) = h.map₀ (K.conn₀ x) := (r₀ x).trans (by rw [map_one, one_mul]; rfl)
    show d (T'.ι₀.toAlgHom (h.map₀ a)) = _ * T'.ι₀.toAlgHom (d₀ (h.map₀ a))
    rw [← c, r, K.isRestriction₀, map_mul, h.map_algebraMap, c, r₀, Algebra.TensorProduct.map_tmul,
      map_one, AlgHom.id_apply]
  · have c (x) : h.map (T.ι₁.toAlgHom x) = T'.ι₁.toAlgHom (h.map₁ x) := DFunLike.congr_fun h.comm₁ x
    have r (x) : d (h.map x) = h.map (K.conn x) := (r x).trans (by rw [map_one, one_mul]; rfl)
    have r₁ (x) : d₁ (h.map₁ x) = h.map₁ (K.conn₁ x) := (r₁ x).trans (by rw [map_one, one_mul]; rfl)
    show d (T'.ι₁.toAlgHom (h.map₁ a)) = _ * T'.ι₁.toAlgHom (d₁ (h.map₁ a))
    rw [← c, r, K.isRestriction₁, map_one, one_mul, c, r₁, map_one, one_mul]

/-- Combinations of connections on a family. -/
theorem exists_combination (K : SignType → FamilyConnection E T) (a b : R) :
    ∃ K' : FamilyConnection E T,
      K'.conn₀ = AffineTorsor.combination (fun i => (K i).conn₀) (a ⊗ₜ 1) (b ⊗ₜ 1) ∧
      K'.conn₁ = AffineTorsor.combination (fun i => (K i).conn₁) (a ⊗ₜ 1) (b ⊗ₜ 1) := by
  have h₀ := AffineTorsor.Hom.IsRestriction.combination (fun i => (K i).isRestriction₀)
    (a ⊗ₜ 1) (b ⊗ₜ 1)
  have h₁ := AffineTorsor.Hom.IsRestriction.combination (fun i => (K i).isRestriction₁)
    (a ⊗ₜ 1) (b ⊗ₜ 1)
  have e₀ (x : R) : (C.res₀ R).restrictScalars k (x ⊗ₜ 1) = x ⊗ₜ 1 := by simp
  have e₁ (x : R) : (C.res₁ R).restrictScalars k (x ⊗ₜ 1) = x ⊗ₜ 1 := by simp
  rw [e₀, e₀] at h₀
  rw [e₁, e₁] at h₁
  exact ⟨⟨_, _, _, AffineTorsor.isConnectionOver_combination (fun i => (K i).isConnection₀) _ _,
    AffineTorsor.isConnectionOver_combination (fun i => (K i).isConnection₁) _ _,
    AffineTorsor.isConnectionOver_combination (fun i => (K i).isConnection) _ _, h₀, h₁⟩, rfl, rfl⟩

end ClassicalLanglands.BunG.TwoChartTorsor

namespace MainEquivalence.SliceBundle

variable [IsAlgClosed k] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {n : ℕ} {F : Type u} [Field F] [Algebra k F]
  {D : Derivation k F F} {V : WeightRep P.torus n} {l : Λ →+ ℤ}

section Families

variable {C : TwoChartCurve k} {E : C.CoordinateFields} {ψ : k ⊗[k] C.A →ₐ[k] F}
  {S : SliceBundle E ψ D V l} {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B']
  [Algebra k B'] {U : TwoChartTorsor H C B} {U' : TwoChartTorsor H C B'}

/-- Each map of the bundle and each pair of coefficients give a member. -/
theorem exists_isMember (φ : TwoChartTorsor.Hom (Algebra.ofId k B) S.torsor U) (a b : B) :
    ∃ K : FamilyConnection E U, S.IsMember φ K a b := by
  choose K hK using fun i => φ.exists_isHorizontal (S.conn i)
  obtain ⟨K', h₀, h₁⟩ := TwoChartTorsor.exists_combination K a b
  have e₀ (i x) : (K i).conn₀ (φ.map₀ x) = φ.map₀ ((S.conn i).conn₀ x) :=
    ((hK i).isRestriction₀ x).trans (by rw [map_one, one_mul]; rfl)
  have e₁ (i x) : (K i).conn₁ (φ.map₁ x) = φ.map₁ ((S.conn i).conn₁ x) :=
    ((hK i).isRestriction₁ x).trans (by rw [map_one, one_mul]; rfl)
  exact ⟨K', fun x => by simp [h₀, e₀, Algebra.smul_def],
    fun x => by simp [h₁, e₁, Algebra.smul_def]⟩

/-- Maps that carry a member to a member are horizontal. -/
theorem IsMember.isHorizontal {φ : TwoChartTorsor.Hom (Algebra.ofId k B) S.torsor U}
    {K : FamilyConnection E U} {a b : B} (hφ : S.IsMember φ K a b) {g : B →ₐ[k] B'}
    (h : TwoChartTorsor.Hom g U U') {K' : FamilyConnection E U'}
    {φ' : TwoChartTorsor.Hom (Algebra.ofId k B') S.torsor U'} (hφ' : S.IsMember φ' K' (g a) (g b))
    (h₀ : h.map₀.comp φ.map₀ = φ'.map₀) (h₁ : h.map₁.comp φ.map₁ = φ'.map₁) :
    h.IsHorizontal K K' where
  isRestriction₀ := .of_image φ.hom₀ K.isConnection₀ K'.isConnection₀
    (TwoChartTorsor.AdjustedConnections.baseDerivation_map E.D₀ g) fun x => by
      have e (x) : h.map₀ (φ.map₀ x) = φ'.map₀ x := DFunLike.congr_fun h₀ x
      rw [map_one, one_mul]
      show K'.conn₀ (h.map₀ (φ.map₀ x)) = h.map₀ (K.conn₀ (φ.map₀ x))
      simp only [e, hφ.apply₀, hφ'.apply₀, map_add, map_mul, h.map_algebraMap₀,
        Algebra.TensorProduct.map_tmul, map_one]
  isRestriction₁ := .of_image φ.hom₁ K.isConnection₁ K'.isConnection₁
    (TwoChartTorsor.AdjustedConnections.baseDerivation_map E.D₁ g) fun x => by
      have e (x) : h.map₁ (φ.map₁ x) = φ'.map₁ x := DFunLike.congr_fun h₁ x
      rw [map_one, one_mul]
      show K'.conn₁ (h.map₁ (φ.map₁ x)) = h.map₁ (K.conn₁ (φ.map₁ x))
      simp only [e, hφ.apply₁, hφ'.apply₁, map_add, map_mul, h.map_algebraMap₁,
        Algebra.TensorProduct.map_tmul, map_one]

end Families

variable [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {E : C.toTwoChartCurve.CoordinateFields}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} {S : SliceBundle E ψ D V l}

/-- Each pair of elements of an algebra gives a member over it. -/
theorem exists_member (S : SliceBundle E ψ D V l) (hE : E.IsDual) {B : Type u} [CommRing B]
    [Algebra k B] (a b : B) :
    ∃ (ρ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))
      (e : ρ.toBunPoint.algebra ≃ₐ[k] B) (x : S.Member ρ), e x.pos = a ∧ e x.neg = b := by
  obtain ⟨U, ⟨φ⟩⟩ := S.torsor.exists_hom (Algebra.ofId k B)
  obtain ⟨K, hK⟩ := exists_isMember φ a b
  obtain ⟨Q, c, q₀, q₁, h, hc⟩ := exists_isConnectionOf_mk hE (R := .of k B) K
  let ρ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))) := ⟨⟨_, Q⟩, c⟩
  let W : Restriction C ρ.toBunPoint := ⟨U, q₀, q₁, h⟩
  let h := (W.hom (restriction C ρ.toBunPoint) (𝟙 _)).comp φ
  exact ⟨ρ, .refl, ⟨a, b, ⟨h.map₀, h.map₁, h.map, h.map_algebraMap₀, h.map_algebraMap₁,
    h.map_algebraMap, h.isEquivariant₀, h.isEquivariant₁, h.isEquivariant, h.comm₀, h.comm₁⟩,
    fun K' hK' => hK.comp (isHorizontal_hom hc hK' (𝟙 ρ)) rfl rfl⟩, rfl, rfl⟩

/-- **Maps of members** are the maps of algebras that are compatible with the coefficients. -/
theorem Member.existsUnique_hom (hE : E.IsDual)
    {σ ρ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (u : S.Member σ)
    (x : S.Member ρ) {f : σ.toBunPoint.algebra →ₐ[k] ρ.toBunPoint.algebra} (h₁ : f u.pos = x.pos)
    (h₂ : f u.neg = x.neg) : ∃! m : σ ⟶ ρ, m.toBunHom.map.hom = f ∧ u.map m = x := by
  let W := restriction C σ.toBunPoint
  obtain ⟨K, hc⟩ := exists_isConnectionOf E W σ.connection
  obtain ⟨K', hK'⟩ := exists_isConnectionOf E (restriction C ρ.toBunPoint) ρ.connection
  obtain ⟨e, ⟨e₀, e₁, e₂⟩, he⟩ := u.hom.existsUnique_factor (χ := f)
    (fun c => ((f.comp (Algebra.ofId k _)).commutes c).symm) x.hom
  have hx := x.isMember K' hK'
  rw [← h₁, ← h₂] at hx
  obtain ⟨m, hm, hm'⟩ := exists_hom_of_isHorizontal (σ := σ) (W := W) hc hK' hE
    (f := CommAlgCat.ofHom f) ((u.isMember K hc).isHorizontal e hx e₀ e₁)
  have hf : m.toBunHom.map.hom = f := congrArg CommAlgCat.Hom.hom hm
  refine ⟨m, ⟨hf, Member.ext ((DFunLike.congr_fun hf _).trans h₁)
    ((DFunLike.congr_fun hf _).trans h₂) (TwoChartTorsor.Hom.ext ?_ ?_ ?_)⟩, fun n hn => ?_⟩
  · exact (congrArg (fun t => t.1.comp u.hom.map₀) hm').trans e₀
  · exact (congrArg (fun t => t.2.1.comp u.hom.map₁) hm').trans e₁
  · exact (congrArg (fun t => t.2.2.comp u.hom.map) hm').trans e₂
  · obtain ⟨hn, rfl⟩ := hn
    obtain ⟨⟨g, t⟩, hg⟩ := n
    obtain ⟨⟨g', t'⟩, hg'⟩ := m
    obtain rfl : g = CommAlgCat.ofHom f := CommAlgCat.hom_ext hn
    obtain rfl : g' = CommAlgCat.ofHom f := hm
    exact LocalSystemPoint.Hom.ext (W.eq_of_hom_eq _ ((he (W.hom _ ⟨_, t⟩) ⟨rfl, rfl, rfl⟩).trans
      (TwoChartTorsor.Hom.ext (congrArg Prod.fst hm') (congrArg (fun t => t.2.1) hm')
        (congrArg (fun t => t.2.2) hm')).symm))

/-- **The universal member** with product of the coefficients `s` is over `R[a, b]`, `a b = s`. -/
theorem exists_universal (hE : E.IsDual) {R : Type u} [CommRing R] [Algebra k R] (s : R) :
    ∃ (σ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) (u : S.Member σ)
      (p : R →ₐ[k] σ.toBunPoint.algebra), u.pos * u.neg = p s ∧ Function.Injective p ∧
        (∀ x, ∃ q : MvPolynomial Bool R, q.eval₂ (p : R →+* _) (Bool.rec u.neg u.pos) = x) ∧
        (IsDomain R → s ≠ 0 → IsDomain σ.toBunPoint.algebra) ∧
          ∀ (ρ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) (x : S.Member ρ)
            (r : R →ₐ[k] ρ.toBunPoint.algebra), x.pos * x.neg = r s →
              ∃! m : σ ⟶ ρ, m.toBunHom.map.hom.comp p = r ∧ u.map m = x := by
  obtain ⟨σ, e, u, h₁, h₂⟩ :=
    S.exists_member hE (ProductAlgebra.gen s true) (ProductAlgebra.gen s false)
  let p : R →ₐ[k] σ.toBunPoint.algebra :=
    e.symm.toAlgHom.comp (IsScalarTower.toAlgHom k R (ProductAlgebra s))
  have hp (x : R) : e (p x) = algebraMap R _ x := e.apply_symm_apply _
  refine ⟨σ, u, p, e.injective ?_, e.symm.injective.comp (ProductAlgebra.injective_algebraMap s),
    fun x => ?_, fun _ hs => ?_, fun ρ x r hr => ?_⟩
  · rw [map_mul, h₁, h₂, hp, ProductAlgebra.gen_mul_gen]
  · obtain ⟨q, hq⟩ := ProductAlgebra.exists_eval₂_eq s (e x)
    refine ⟨q, e.injective (Eq.trans ?_ hq)⟩
    have h₃ : (e : σ.toBunPoint.algebra →+* ProductAlgebra s).comp p = algebraMap R _ :=
      RingHom.ext hp
    have h₄ : (e : σ.toBunPoint.algebra →+* ProductAlgebra s) ∘ Bool.rec u.neg u.pos =
      ProductAlgebra.gen s := funext fun i => by cases i; exacts [h₂, h₁]
    rw [← h₃, ← h₄, ← MvPolynomial.eval₂_comp_left]
    rfl
  · have := ProductAlgebra.isDomain s hs
    exact e.toMulEquiv.isDomain _
  · let f := ProductAlgebra.lift s r hr
    have hf (i) : f (ProductAlgebra.gen s i) = Bool.rec x.neg x.pos i :=
      ProductAlgebra.lift_gen s r hr i
    obtain ⟨m, ⟨hm, hm'⟩, h⟩ := u.existsUnique_hom hE x (f := f.comp e.toAlgHom)
      ((congrArg f h₁).trans (hf true)) ((congrArg f h₂).trans (hf false))
    refine ⟨m, ⟨?_, hm'⟩, fun n hn => h n ⟨?_, hn.2⟩⟩
    · rw [hm]
      exact AlgHom.ext fun y => (congrArg f (hp y)).trans (ProductAlgebra.lift_algebraMap s r hr y)
    · have hg : n.toBunHom.map.hom.comp e.symm.toAlgHom = f := by
        refine ProductAlgebra.algHom_ext s (fun y => (DFunLike.congr_fun hn.1 y).trans
          (ProductAlgebra.lift_algebraMap s r hr y).symm) fun i => Eq.trans ?_ (hf i).symm
        cases i
        · exact (congrArg _ (e.symm_apply_eq.2 h₂.symm)).trans (congrArg Member.neg hn.2)
        · exact (congrArg _ (e.symm_apply_eq.2 h₁.symm)).trans (congrArg Member.pos hn.2)
      rw [← hg]
      exact AlgHom.ext fun y => congrArg _ (e.symm_apply_apply y).symm

end MainEquivalence.SliceBundle

end
