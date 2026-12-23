import Canon.Lemmas.MainEquivalence.Contraction.CommonPoints
import Canon.Lemmas.MainEquivalence.Contraction.RootedCharts
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# Common points of charts of gerbes of square roots

The charts of a gerbe of square roots over two contracting charts have common points if the two
charts have: these are given by a common point of the charts and two generators of the same root,
that is, by two units. So the dimension grows by at most two.

## Main results

* `LaurentPolynomial.exists_path`
* `DerivedGeometry.ClassicalPrestack.ContractingChart.CommonPoint.exists_squareRoot`
-/

noncomputable section

universe u

open CategoryTheory LaurentPolynomial LanglandsStatement

namespace LaurentPolynomial

variable {k A B S : Type*} [CommRing k] [CommRing A] [CommRing B] [CommRing S] [Algebra k A]
  [Algebra k B] [Algebra k S]

/-- Laurent polynomials over a reduced ring are reduced. -/
theorem isReduced (h : IsReduced A) : IsReduced A[T;T⁻¹] :=
  isReduced_localizationPreserves (.powers (Polynomial.X : Polynomial A)) _
    ⟨fun _ hp ↦ Polynomial.ext fun i ↦ (Polynomial.isNilpotent_iff.1 hp i).eq_zero⟩

/-- Laurent polynomials over an algebra of finite type. -/
theorem finiteType (h : Algebra.FiniteType k A) : Algebra.FiniteType k A[T;T⁻¹] :=
  .trans h inferInstance

/-- The Krull dimension of Laurent polynomials. -/
theorem ringKrullDim_le [IsNoetherianRing A] : ringKrullDim A[T;T⁻¹] ≤ ringKrullDim A + 1 :=
  (IsLocalization.ringKrullDim_le (.powers (Polynomial.X : Polynomial A))).trans
    Polynomial.ringKrullDim_of_isNoetherianRing.le

/-- Homomorphisms on an algebra of Laurent polynomials. -/
theorem exists_algHom (e : B ≃ₐ[k] A[T;T⁻¹]) (f : A →ₐ[k] S) {u : S} (hu : IsUnit u) :
    ∃ F : B →ₐ[k] S, (∀ a, F (e.symm (C a)) = f a) ∧ F (e.symm (T 1)) = u := by
  let F : A[T;T⁻¹] →ₐ[k] S :=
    { eval₂ f.toRingHom hu.unit with
      commutes' := fun a ↦ (eval₂_C _ _ _).trans (f.commutes a) }
  refine ⟨F.comp e.toAlgHom, fun a ↦ ?_, ?_⟩
  · exact (congrArg F (e.apply_symm_apply _)).trans (eval₂_C _ _ _)
  · exact (congrArg F (e.apply_symm_apply _)).trans ((eval₂_T _ _ _).trans (by simp))

/-- **Contractions of Laurent polynomials.** A path of endomorphisms of an algebra that leads to a
smaller algebra extends to the Laurent polynomials and fixes the variable. -/
theorem exists_path {K : Type*} [CommRing K] [Algebra k K] (e : B ≃ₐ[k] A[T;T⁻¹])
    {path : A →ₐ[k] Polynomial A} {proj : A →ₐ[k] K} {incl : K →ₐ[k] A}
    (h₁ : ∀ a, (path a).eval 1 = a) (h₀ : ∀ a, (path a).eval 0 = incl (proj a)) :
    ∃ (path' : B →ₐ[k] Polynomial B) (proj' : B →ₐ[k] K[T;T⁻¹]) (incl' : K[T;T⁻¹] →ₐ[k] B),
      (∀ b, (path' b).eval 1 = b) ∧ (∀ b, (path' b).eval 0 = incl' (proj' b)) ∧
      (∀ a, path' (e.symm (C a)) = (path a).map (e.symm.toRingHom.comp C)) ∧
      path' (e.symm (T 1)) = Polynomial.C (e.symm (T 1)) := by
  let ι : A →ₐ[k] B := e.symm.toAlgHom.comp (IsScalarTower.toAlgHom k A A[T;T⁻¹])
  have ht : IsUnit (e.symm (T 1)) := (isUnit_T 1).map e.symm
  obtain ⟨path', hC, hT⟩ := exists_algHom e ((Polynomial.mapAlgHom ι).comp path)
    (ht.map Polynomial.C)
  obtain ⟨proj', hC', hT'⟩ := exists_algHom e ((IsScalarTower.toAlgHom k K K[T;T⁻¹]).comp proj)
    (isUnit_T 1)
  obtain ⟨incl', hC'', hT''⟩ := exists_algHom (AlgEquiv.refl (R := k) (A₁ := K[T;T⁻¹]))
    (ι.comp incl) ht
  have hev (x : k) (a : A) : (path' (e.symm (C a))).eval (algebraMap k B x) =
      ι ((path a).eval (algebraMap k A x)) := by
    rw [hC]
    refine (Polynomial.eval_map _ _).trans ?_
    exact (congrArg (fun y ↦ Polynomial.eval₂ ι.toRingHom y _) (ι.commutes x).symm).trans
      (Polynomial.eval₂_hom _ _)
  let ev (x : B) : Polynomial B →ₐ[k] B := (Polynomial.aeval x).restrictScalars k
  have hev' (x : B) (p : Polynomial B) : ev x p = p.eval x := Polynomial.aeval_def x p
  refine ⟨path', proj', incl', fun b ↦ ?_, fun b ↦ ?_, hC, hT⟩
  · rw [← hev']
    refine DFunLike.congr_fun (algHom_ext_of_laurentPolynomial e (φ := (ev 1).comp path')
      (ψ := AlgHom.id k B) (fun a ↦ ?_) ?_) b
    · have h := hev 1 a
      rw [map_one, map_one, h₁] at h
      exact (hev' _ _).trans h
    · exact (hev' _ _).trans ((congrArg (Polynomial.eval 1) hT).trans Polynomial.eval_C)
  · rw [← hev']
    refine DFunLike.congr_fun (algHom_ext_of_laurentPolynomial e (φ := (ev 0).comp path')
      (ψ := incl'.comp proj') (fun a ↦ ?_) ?_) b
    · have h := hev 0 a
      rw [map_zero, map_zero, h₀] at h
      exact (hev' _ _).trans (h.trans ((congrArg incl' (hC' a)).trans (hC'' _)).symm)
    · exact (hev' _ _).trans ((congrArg (Polynomial.eval 0) hT).trans (Polynomial.eval_C.trans
        ((congrArg incl' hT').trans hT'').symm))

end LaurentPolynomial

namespace DerivedGeometry.ClassicalPrestack

open SatakeTheory.CoarseFunctor (span_singleton_map_eq_top)
open SatakeTheory.CoarseFunctor.Presentation (IsRootedPoint span_root_eq_top span_square_self)

section

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {L : StackLine X}

/-- Homomorphisms on the algebra of a universal square root with a generator agree if they agree on
the algebra of the given point and on the square of the generator. -/
theorem algHom_ext_of_isRootedPoint {a : X.obj} {b : SquareRootPoint L} {m : a ⟶ b.point}
    {δ : b.root} (hδ : IsRootedPoint m δ) {ω : L.module a}
    (hω : Submodule.span (X.p.obj a) {ω} = ⊤) {u : X.p.obj b.point}
    (hu : b.square δ δ = u • L.map m ω) {S : Type u} [CommRing S] [Algebra k S]
    {φ ψ : X.p.obj b.point →ₐ[k] S} (h : ∀ r, φ ((X.p.map m).hom r) = ψ ((X.p.map m).hom r))
    (h' : φ u = ψ u) : φ = ψ := by
  obtain ⟨b₀, n, ε, e, hε, hn, hsq⟩ := exists_isRootedPoint_laurentPolynomial hω
  obtain ⟨g, ⟨hg, hgδ⟩, -⟩ := hδ.existsUnique n ε hε.span_eq_top
  obtain ⟨g₀, ⟨hg₀, hgε⟩, -⟩ := hε.existsUnique m δ hδ.span_eq_top
  have hgg : g ≫ g₀ = 𝟙 b := (hδ.existsUnique m δ hδ.span_eq_top).unique
    ⟨by rw [SquareRootPoint.comp_point, ← Category.assoc, hg, hg₀],
      by rw [SquareRootPoint.comp_root, hgδ, hgε]⟩ ⟨Category.comp_id _, rfl⟩
  have hid (r) : (X.p.map g₀.point).hom ((X.p.map g.point).hom r) = r := by
    have h₁ := congrArg (fun f : b ⟶ b ↦ (X.p.map f.point).hom r) hgg
    rwa [SquareRootPoint.comp_point, X.p.map_comp, SquareRootPoint.id_point, X.p.map_id] at h₁
  have hT : (X.p.map g₀.point).hom (e.symm (T 1)) = u :=
    map_eq_of_square_eq hω hsq g₀ (by rw [hgε, hg₀, hu])
  have key : φ.comp (X.p.map g₀.point).hom = ψ.comp (X.p.map g₀.point).hom :=
    algHom_ext_of_laurentPolynomial e (fun r ↦ by
      have h₁ : (X.p.map g₀.point).hom (e.symm (C r)) = (X.p.map m).hom r := by
        rw [e.symm_apply_eq.2 (hn r).symm, ← hg₀, X.p.map_comp]
        rfl
      exact (congrArg φ h₁).trans ((h r).trans (congrArg ψ h₁).symm))
      ((congrArg φ hT).trans (h'.trans (congrArg ψ hT).symm))
  exact AlgHom.ext fun r ↦ hid r ▸ DFunLike.congr_fun key _

end

section

attribute [local instance] ContractingChart.CommonPoint.commRing
  ContractingChart.CommonPoint.algebra ContractingChart.CommonPoint.core_finiteType

variable {k : Type u} [Field k] {X : ClassicalPrestack k} {L : StackLine X}

/-- **Common points of charts of gerbes of square roots.** -/
theorem ContractingChart.CommonPoint.exists_squareRoot {c c' : X.ContractingChart}
    (p : c.CommonPoint c') {ω : L.module c.point} {ω' : L.module c'.point}
    (hω : Submodule.span (X.p.obj c.point) {ω} = ⊤)
    (hω' : Submodule.span (X.p.obj c'.point) {ω'} = ⊤)
    {d d' : (squareRootGerbe L).ContractingChart}
    {m : c.point ⟶ SquareRootPoint.point (L := L) d.point}
    {δ : SquareRootPoint.root (L := L) d.point} (hδ : IsRootedPoint m δ)
    (hz : d.zeroIdeal = c.zeroIdeal.map (X.p.map m).hom)
    {m' : c'.point ⟶ SquareRootPoint.point (L := L) d'.point}
    {δ' : SquareRootPoint.root (L := L) d'.point} (hδ' : IsRootedPoint m' δ')
    (hz' : d'.zeroIdeal = c'.zeroIdeal.map (X.p.map m').hom) :
    ∃ q : d.CommonPoint d', ringKrullDim q.core ≤ ringKrullDim p.core + 2 := by
  let A := X.p.obj p.point
  have hA : IsReduced A := p.isReduced
  have hAf : Algebra.FiniteType k A := p.finiteType
  have hω₀ := span_singleton_map_eq_top L hω p.fst
  have hω₀' := span_singleton_map_eq_top L hω' p.snd
  obtain ⟨b, n, ε, e, hε, hn, hsq⟩ := exists_isRootedPoint_laurentPolynomial hω₀
  obtain ⟨(Q : SquareRootPoint L), (t : b ⟶ Q), i, ht⟩ := (squareRootGerbe L).exists_lift_iso b
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj b.point) (X.p.obj b.point)[T;T⁻¹]))
  let e₂ : X.p.obj Q.point ≃ₐ[k] (X.p.obj b.point)[T;T⁻¹] := (CommAlgCat.algEquivOfIso i).symm
  have ht₂ (r) : (X.p.map t.point).hom r = e₂.symm (C r) :=
    congrArg (fun f ↦ f.hom r) ht
  let s : X.p.obj Q.point := e₂.symm (T 1)
  have hs : IsUnit s := (isUnit_T 1).map e₂.symm
  have htε := span_root_eq_top t hε.span_eq_top
  have hsε : Submodule.span (X.p.obj Q.point) {s • t.root ε} = ⊤ :=
    (Submodule.span_singleton_smul_eq hs _).trans htε
  obtain ⟨F, ⟨hF, hFδ⟩, -⟩ := hδ.existsUnique (p.fst ≫ n ≫ t.point) (t.root ε) htε
  obtain ⟨F', ⟨hF', hFδ'⟩, -⟩ := hδ'.existsUnique (p.snd ≫ n ≫ t.point) (s • t.root ε) hsε
  obtain ⟨path₁, proj₁, incl₁, h₁, h₀, hC, hT⟩ := exists_path e p.eval_one_path p.eval_zero_path
  obtain ⟨path, proj, incl, h₁', h₀', hC', hT'⟩ := exists_path e₂ h₁ h₀
  let N : A →ₐ[k] X.p.obj Q.point := (X.p.map t.point).hom.comp (X.p.map n).hom
  have hCC {y : X.p.obj b.point} (hy : path₁ y = Polynomial.C y) :
      path ((X.p.map t.point).hom y) = Polynomial.C ((X.p.map t.point).hom y) := by
    rw [ht₂, hC', hy]
    exact Polynomial.map_C _
  have hN {a : A} (ha : p.path a = Polynomial.C a) : path (N a) = Polynomial.C (N a) :=
    hCC (y := (X.p.map n).hom a) (by
      rw [← e.symm_apply_eq.2 (hn a).symm, hC, ha]
      exact Polynomial.map_C _)
  have hpath {c : X.ContractingChart} {ω : L.module c.point}
      (hω : Submodule.span (X.p.obj c.point) {ω} = ⊤) {d : (squareRootGerbe L).ContractingChart}
      {m : c.point ⟶ SquareRootPoint.point (L := L) d.point}
      {δ : SquareRootPoint.root (L := L) d.point} (hδ : IsRootedPoint m δ)
      {f : c.point ⟶ p.point}
      (hf : ∀ r, p.path ((X.p.map f).hom r) = Polynomial.C ((X.p.map f).hom r))
      {F : SquareRootPoint.Hom (L := L) d.point Q} (hF : m ≫ F.point = f ≫ n ≫ t.point)
      {σ : X.p.obj Q.point} (hσ : path σ = Polynomial.C σ) (hFδ : F.root δ = σ • t.root ε) (r) :
      path ((X.p.map F.point).hom r) = Polynomial.C ((X.p.map F.point).hom r) := by
    have hm := span_singleton_map_eq_top L hω m
    obtain ⟨u, hu⟩ := exists_units_smul_eq hm (span_square_self _ hδ.span_eq_top)
    obtain ⟨v, hv⟩ := exists_units_smul_eq hω₀ (span_singleton_map_eq_top L hω f)
    refine DFunLike.congr_fun (algHom_ext_of_isRootedPoint hδ hω hu.symm
      (φ := path.comp (X.p.map F.point).hom)
      (ψ := (IsScalarTower.toAlgHom k _ (Polynomial (X.p.obj Q.point))).comp (X.p.map F.point).hom)
      (fun r ↦ ?_) ?_) r
    · have h : (X.p.map F.point).hom ((X.p.map m).hom r) = N ((X.p.map f).hom r) := by
        have h := congrArg (fun φ ↦ (X.p.map φ).hom r) hF
        simp only [X.p.map_comp] at h
        exact h
      exact (congrArg path h).trans ((hN (hf r)).trans (congrArg Polynomial.C h).symm)
    · have h₁ : (X.p.map F.point).hom u * N v = σ * σ * (X.p.map t.point).hom (e.symm (T 1)) := by
        refine smul_left_injective_of_span_eq_top (span_singleton_map_eq_top L hω₀ (n ≫ t.point)) ?_
        have h₁ := F.map_square δ δ
        have h₂ := t.map_square ε ε
        have hNv : (X.p.map (n ≫ t.point)).hom v = N v := by rw [X.p.map_comp]; rfl
        rw [← hu, L.map_smul, ← L.map_comp, hF, L.map_comp, ← hv, L.map_smul, hNv, hFδ, map_smul,
          LinearMap.map_smul₂, ← h₂, hsq, L.map_smul, ← mul_smul, ← mul_smul, ← mul_smul] at h₁
        exact h₁.trans (congrArg _ (L.map_comp n t.point _).symm)
      have h₂ : p.path v = Polynomial.C (v : A) := by
        obtain ⟨-, h⟩ := Polynomial.isUnit_iff_coeff_isUnit_isNilpotent.1 (v.isUnit.map p.path)
        have h' : p.path v = Polynomial.C ((p.path v).coeff 0) := Polynomial.ext fun i ↦ by
          rw [Polynomial.coeff_C]
          split_ifs with hi
          · rw [hi]
          · exact (h i hi).eq_zero
        have h₁ := p.eval_one_path v
        rw [h', Polynomial.eval_C] at h₁
        rw [h', h₁]
      have h₃ : IsUnit (Polynomial.C (N v)) := (v.isUnit.map N).map Polynomial.C
      refine h₃.mul_left_injective ?_
      change path ((X.p.map F.point).hom u) * _ = Polynomial.C ((X.p.map F.point).hom u) * _
      rw [← Polynomial.C_mul, ← hN h₂, ← map_mul, h₁, map_mul, map_mul, hσ, hCC hT,
        ← Polynomial.C_mul, ← Polynomial.C_mul]
  have hft₁ := (LaurentPolynomial.finiteType hAf).equiv e.symm
  have hcore : Algebra.FiniteType k p.core[T;T⁻¹] := LaurentPolynomial.finiteType inferInstance
  have hnoe : IsNoetherianRing p.core := Algebra.FiniteType.isNoetherianRing k _
  have hnoe' : IsNoetherianRing p.core[T;T⁻¹] := Algebra.FiniteType.isNoetherianRing k _
  have hred₁ : IsReduced (X.p.obj b.point) := by
    have := LaurentPolynomial.isReduced hA
    exact isReduced_of_injective e e.injective
  have hker {c : X.ContractingChart} {d : (squareRootGerbe L).ContractingChart}
      {m : c.point ⟶ SquareRootPoint.point (L := L) d.point}
      (hz : d.zeroIdeal = c.zeroIdeal.map (X.p.map m).hom) {R : SquareRootPoint L}
      (G : SquareRootPoint.Hom (L := L) d.point R) :
      d.zeroIdeal ≤ RingHom.ker (X.p.map G.point).hom ↔
        c.zeroIdeal ≤ RingHom.ker (X.p.map (m ≫ G.point)).hom := by
    refine (iff_of_eq (congrArg (· ≤ _) hz)).trans (Ideal.map_le_iff_le_comap.trans ?_)
    rw [Functor.map_comp]
    rfl
  have huniv (R : SquareRootPoint L) (f : SquareRootPoint.Hom (L := L) d.point R)
      (f' : SquareRootPoint.Hom (L := L) d'.point R) (hR : IsReduced (X.p.obj R.point))
      (hf : d.zeroIdeal ≤ RingHom.ker (X.p.map f.point).hom)
      (hf' : d'.zeroIdeal ≤ RingHom.ker (X.p.map f'.point).hom) :
      ∃! ψ : Q ⟶ R, F ≫ ψ = f ∧ F' ≫ ψ = f' := by
    obtain ⟨φ, ⟨hφ, hφ'⟩, huniq⟩ := p.existsUnique_hom (m ≫ f.point) (m' ≫ f'.point) hR
      ((hker hz f).1 hf) ((hker hz' f').1 hf')
    have hx := span_root_eq_top f hδ.span_eq_top
    have hx' := span_root_eq_top f' hδ'.span_eq_top
    obtain ⟨χ, ⟨hχ, hχε⟩, hχu⟩ := hε.existsUnique φ (f.root δ) hx
    obtain ⟨σ, hσ⟩ := exists_units_smul_eq hx hx'
    obtain ⟨Ψ, hΨC, hΨT⟩ := exists_algHom e₂ (X.p.map χ.point).hom σ.isUnit
    obtain ⟨ψ, hψ, htψ⟩ := (squareRootGerbe L).exists_factor t χ (CommAlgCat.ofHom Ψ)
      (CommAlgCat.hom_ext (AlgHom.ext fun r ↦ ((congrArg Ψ (ht₂ r)).trans (hΨC r)).symm))
    have hψs : (X.p.map ψ.point).hom s = σ := (congrArg (fun f ↦ f.hom s) hψ).trans hΨT
    have htψ₀ : t.point ≫ ψ.point = χ.point := congrArg SquareRootPoint.Hom.point htψ
    have htψ₁ : ψ.root (t.root ε) = f.root δ :=
      (DFunLike.congr_fun (congrArg SquareRootPoint.Hom.root htψ) ε).trans hχε
    refine ⟨ψ, ⟨?_, ?_⟩, fun ψ' ⟨h₁, h₂⟩ ↦ ?_⟩
    · refine (hδ.existsUnique (m ≫ f.point) (f.root δ) hx).unique ⟨?_, ?_⟩ ⟨rfl, rfl⟩
      · change m ≫ F.point ≫ ψ.point = _
        rw [← Category.assoc, hF, Category.assoc, Category.assoc, htψ₀, hχ, hφ]
      · exact (congrArg ψ.root hFδ).trans htψ₁
    · refine (hδ'.existsUnique (m' ≫ f'.point) (f'.root δ') hx').unique ⟨?_, ?_⟩ ⟨rfl, rfl⟩
      · change m' ≫ F'.point ≫ ψ.point = _
        rw [← Category.assoc, hF', Category.assoc, Category.assoc, htψ₀, hχ, hφ']
      · refine (congrArg ψ.root hFδ').trans ?_
        rw [ψ.root_smul, hψs, htψ₁, hσ]
    · have h₁' : F.point ≫ ψ'.point = f.point := congrArg SquareRootPoint.Hom.point h₁
      have h₂' : F'.point ≫ ψ'.point = f'.point := congrArg SquareRootPoint.Hom.point h₂
      have hδf : ψ'.root (t.root ε) = f.root δ := (congrArg ψ'.root hFδ).symm.trans
        (DFunLike.congr_fun (congrArg SquareRootPoint.Hom.root h₁) δ)
      have hδf' : ψ'.root (F'.root δ') = f'.root δ' :=
        DFunLike.congr_fun (congrArg SquareRootPoint.Hom.root h₂) δ'
      have h₃ : t ≫ ψ' = χ := by
        refine hχu _ ⟨huniq _ ⟨?_, ?_⟩, hδf⟩
        · change p.fst ≫ n ≫ t.point ≫ ψ'.point = _
          rw [← h₁', ← Category.assoc m, hF, Category.assoc, Category.assoc]
        · change p.snd ≫ n ≫ t.point ≫ ψ'.point = _
          rw [← h₂', ← Category.assoc m', hF', Category.assoc, Category.assoc]
      have h₄ : (X.p.map ψ'.point).hom s = σ := by
        refine smul_left_injective_of_span_eq_top hx ?_
        rw [hFδ', ψ'.root_smul, hδf, ← hσ] at hδf'
        exact hδf'
      refine (squareRootGerbe L).hom_ext_of_factor t (CommAlgCat.hom_ext
        (algHom_ext_of_laurentPolynomial e₂ (fun r ↦ ?_) (h₄.trans hψs.symm))) (h₃.trans htψ.symm)
      have hc (g : Q ⟶ R) : (X.p.map (t ≫ g).point).hom r =
          (X.p.map g.point).hom ((X.p.map t.point).hom r) :=
        congrArg (fun f ↦ f.hom r) (X.p.map_comp t.point g.point)
      rw [← ht₂]
      exact (hc ψ').symm.trans ((congrArg (fun g : b ⟶ R ↦ (X.p.map g.point).hom r)
        (h₃.trans htψ.symm)).trans (hc ψ))
  refine ⟨{
    point := Q
    isReduced := by
      have := LaurentPolynomial.isReduced hred₁
      exact isReduced_of_injective e₂ e₂.injective
    finiteType := (LaurentPolynomial.finiteType hft₁).equiv e₂.symm
    fst := F
    snd := F'
    map_fst := (hker hz F).2 (hF ▸ p.map_fst.trans fun r hr ↦ by
      rw [Functor.map_comp]
      exact (congrArg (X.p.map (n ≫ t.point)).hom hr).trans (map_zero _))
    map_snd := (hker hz' F').2 (hF' ▸ p.map_snd.trans fun r hr ↦ by
      rw [Functor.map_comp]
      exact (congrArg (X.p.map (n ≫ t.point)).hom hr).trans (map_zero _))
    existsUnique_hom := fun {R} f f' hR hf hf' ↦ huniv R f f' hR hf hf'
    path := path
    path_fst := hpath hω hδ p.path_fst hF (σ := 1) (map_one path) (by rw [hFδ, one_smul])
    path_snd := hpath hω' hδ' p.path_snd hF' hT' hFδ'
    eval_one_path := h₁'
    core := p.core[T;T⁻¹][T;T⁻¹]
    core_finiteType := LaurentPolynomial.finiteType hcore
    proj := proj
    incl := incl
    eval_zero_path := h₀' }, ?_⟩
  refine LaurentPolynomial.ringKrullDim_le.trans
    ((add_le_add_left LaurentPolynomial.ringKrullDim_le 1).trans ?_)
  rw [add_assoc, one_add_one_eq_two]

end

end DerivedGeometry.ClassicalPrestack
