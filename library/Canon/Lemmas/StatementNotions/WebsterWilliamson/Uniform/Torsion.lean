import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.PointSheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StratumPoints
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Links
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Systems
import Mathlib.Topology.Spectral.ConstructibleTopology

/-!
# Torsion maps between uniform systems

The stalks of a uniform system of sheaves take finitely many values on an atlas. So a map between
uniform Weil systems is torsion, if its maps of the stalks at the points over finite fields are.

## Main results

* `WebsterWilliamson.exists_smul_eq_zero_of_isUniform`
-/

open CategoryTheory Limits Opposite TensorProduct TopologicalSpace Topology

noncomputable section

namespace WebsterWilliamson

theorem smul_id_eq_zero {A : Type*} [Category* A] [Preadditive A] {X Y : A} (e : X ≅ Y) {n : ℕ}
    (h : n • 𝟙 X = 0) : n • 𝟙 Y = 0 := by
  rw [← e.inv_hom_id, ← Category.id_comp e.hom, ← Preadditive.comp_nsmul, ← Preadditive.nsmul_comp,
    h, zero_comp, comp_zero]

/-- A noetherian spectrum is the union of finitely many given neighbourhoods of points in their
closures. -/
theorem exists_finset_mem_closure {A : Type*} [CommRing A] [IsNoetherianRing A]
    {U : PrimeSpectrum A → Set (PrimeSpectrum A)} (hU : ∀ y, IsOpen (U y)) (hy : ∀ y, y ∈ U y) :
    ∃ t : Finset (PrimeSpectrum A), ∀ x, ∃ y ∈ t, x ∈ closure {y} ∩ U y := by
  have h (y : PrimeSpectrum A) : IsOpen[constructibleTopology (PrimeSpectrum A)]
      (closure {y} ∩ U y) :=
    @IsOpen.inter _ (constructibleTopology _) _ _
      ((NoetherianSpace.isCompact _).isOpen_constructibleTopology_of_isClosed isClosed_closure)
      ((NoetherianSpace.isCompact _).isOpen_constructibleTopology_of_isOpen (hU y))
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (X := WithConstructibleTopology (PrimeSpectrum A))
    (fun y ↦ WithTopology.ofTopology ⁻¹' (closure {y} ∩ U y)) h
    fun x _ ↦ Set.mem_iUnion.2 ⟨x.ofTopology, subset_closure rfl, hy _⟩
  refine ⟨t, fun x ↦ ?_⟩
  simpa [and_left_comm] using ht (Set.mem_univ (.toTopology _ x))

open QuotientStack QuotientStack.LisseEtale Weil

section

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] [IsAlgClosure k F] {R : Type} [CommRing R]
  {K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} {p : LisseEtale S F}
  {Z U : Set (PrimeSpectrum p.ring)} {P Q : GeometricPoint S F} {f : P.scheme ⟶ p}

/-- If a sheaf is constant over a nonempty open subset of an irreducible closed subset, then its
stalks there are isomorphic. -/
theorem IsConstantOver.nonempty_iso (h : IsConstantOver (Z ∩ U) K) (hZ : IsClosed Z)
    (hZ' : IsIrreducible Z) (hU : IsOpen U) (hf : IsEtale f) (hP : spectrumMap f P.prime ∈ Z ∩ U)
    {g : Q.scheme ⟶ p} (hg : IsEtale g) (hQ : spectrumMap g Q.prime ∈ Z ∩ U) :
    Nonempty (P.toPoint.sheafFiber.obj K ≅ Q.toPoint.sheafFiber.obj K) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨-, P', a, σ, -, h₁⟩ := h P f hf hP
  obtain ⟨-, Q', b, τ, -, h₂⟩ := h Q g hg hQ
  obtain ⟨T, c, d, -, -, e, hT⟩ := exists_link (a.2.1.comp hf) (b.2.1.comp hg) hZ hZ' hU ⟨_, hP⟩
    ⟨_, hP.1, P'.prime, congrArg (spectrumMap f) (GeometricPoint.comap_prime a)⟩
    ⟨_, hQ.1, Q'.prime, congrArg (spectrumMap g) (GeometricPoint.comap_prime b)⟩
  have := h₁ T c hT
  have := h₂ T d (e ▸ hT)
  exact ⟨asIso (σ ≫ (valueTrans c).app K) ≪≫ (asIso (τ ≫ (valueTrans d).app K)).symm⟩

/-- If a sheaf is constant over a nonempty open subset of an irreducible closed subset and `n` kills
one of its stalks there, then `n` kills all sections near the points there. -/
theorem IsConstantOver.vanishesAt_smul (h : IsConstantOver (Z ∩ U) K) (hZ : IsClosed Z)
    (hZ' : IsIrreducible Z) (hU : IsOpen U) (hf : IsEtale f) (hP : spectrumMap f P.prime ∈ Z ∩ U)
    {n : ℕ} (hn : n • 𝟙 (P.toPoint.sheafFiber.obj K) = 0) (g : Q.scheme ⟶ p)
    (hQ : spectrumMap g Q.prime ∈ Z ∩ U) (s : K.obj.obj (op Q.scheme)) :
    Weil.VanishesAt K (n • s) Q.prime := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  let P₀ : GeometricPoint S F := ⟨p, Q.value.comp g.algHom, by
    rw [AlgHom.comp_assoc, g.comp_structureMap, Q.value_comp_structureMap]⟩
  obtain ⟨i⟩ := h.nonempty_iso hZ hZ' hU hf hP (Q := P₀) (g := 𝟙 p) .id hQ
  obtain ⟨-, Q₀, a₀, σ, -, h⟩ := h P₀ (𝟙 p) .id hQ
  obtain ⟨Q', a, b, e, -⟩ := Q.exists_lift g a₀.2.1 Q₀.prime (GeometricPoint.comap_prime a₀).symm
  have := h Q' b (by
    refine (congrArg (spectrumMap · Q'.prime)
      ((congrArg (b ≫ ·) (Category.comp_id a₀.1)).trans e.symm)).symm ▸ ?_
    exact (congrArg (spectrumMap g) (GeometricPoint.comap_prime a)).symm ▸ hQ)
  have hn' := smul_id_eq_zero (i ≪≫ asIso (σ ≫ (valueTrans b).app K)) hn
  have h₁ := vanishesAt_of_map a.2.1 (s := n • s) ((germ_eq_zero_iff K (𝟙 Q') _).1 (by
    rw [map_nsmul, map_nsmul]
    exact congr($hn' (germ K (𝟙 Q') (K.obj.map a.1.op s)))))
  exact (GeometricPoint.comap_prime a) ▸ h₁

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {T : Type} [CommRing T] [Algebra k T] [Algebra.FiniteType k T] {x : S.Points T}

/-- Every scheme over a quotient stack has a map to an atlas. -/
theorem QuotientStack.IsAtlas.nonempty_lisseHom (hx : IsAtlas x) (q : LisseEtale S F) :
    Nonempty (q ⟶ hx.1.scheme F) := by
  obtain ⟨f, hf⟩ := hx.2 q.ring q.point
  let g : F ⊗[k] T →ₐ[k] q.ring := Algebra.TensorProduct.productMap q.structureMap f
  have hg : g.comp Algebra.TensorProduct.includeRight = f := by simp [g]
  exact ⟨.mk (q := hx.1.scheme F) g (Algebra.TensorProduct.productMap_left ..) 1
    ((one_smul _ _).trans (hf.symm.trans ((congrArg (QuotientStack.mapPoint · x) hg.symm).trans
      (mapPoint_comp ..))))⟩

variable {R : Type} [CommRing R]

/-- A uniform Weil system is torsion, if its stalks at the points over finite fields are. -/
theorem exists_smul_id_eq_zero {V : WeilSystem S F R} (hV : IsUniform V.obj.a) (hx : IsAtlas x)
    {ℓ : ℕ} (h : ∀ (P : GeometricPoint S F) (n : ℕ) (_ : frobeniusPoint^[n] P.toPoint ≅ P.toPoint),
      n ≠ 0 → ∃ N : ℕ, ∀ m, ℓ ^ N • 𝟙 ((memberStalk P.toPoint m).obj V) = 0) :
    ∃ N : ℕ, ℓ ^ N • 𝟙 V = 0 := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  let p := hx.1.scheme F
  have : IsNoetherianRing p.ring := Algebra.FiniteType.isNoetherianRing F (F ⊗[k] T)
  have : IsJacobsonRing p.ring := isJacobsonRing_of_finiteType (A := F) (B := F ⊗[k] T)
  have key (y : PrimeSpectrum p.ring) : ∃ U, IsOpen U ∧ y ∈ U ∧ ∃ N, ∀ m (Q : GeometricPoint S F)
      (g : Q.scheme ⟶ p), spectrumMap g Q.prime ∈ closure {y} ∩ U →
        ∀ s : (V.obj.a.obj m).obj.obj (op Q.scheme),
          Weil.VanishesAt (V.obj.a.obj m) (ℓ ^ N • s) Q.prime := by
    have hy := isIrreducible_singleton (x := y).closure
    obtain ⟨U, hU, hU', h'⟩ := hV p (closure {y}) isClosed_closure hy
    obtain ⟨P, hP, hP'⟩ := nonempty_inter_closedPoints hU'
      (isClosed_closure.isLocallyClosed.inter hU.isLocallyClosed)
    obtain ⟨e, rfl⟩ := exists_prime_atlasPoint_eq hx.1 P
      ((PrimeSpectrum.isClosed_singleton_iff_isMaximal P).1 hP')
    obtain ⟨r, hr, hr'⟩ := exists_pow_card_pow e
    obtain ⟨i⟩ := nonempty_iterate_atlasPoint_iso F hx.1 e hr'
    obtain ⟨N, hN⟩ := h _ r i hr
    obtain ⟨z, hz, hz'⟩ := hU'
    exact ⟨U, hU, (specializes_iff_mem_closure.2 hz).mem_open hU hz', N, fun m Q g hg s ↦
      (h' m).vanishesAt_smul isClosed_closure hy hU (P := atlasPoint F hx.1 e) (f := 𝟙 p) .id hP
        (hN m) g hg s⟩
  choose U hU hU' N hN using key
  obtain ⟨t, ht⟩ := exists_finset_mem_closure hU hU'
  refine ⟨t.sup N, ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext (NatTrans.ext
    (funext fun m ↦ Sheaf.hom_ext (NatTrans.ext (funext fun q ↦ ModuleCat.hom_ext
      (LinearMap.ext fun s ↦ ?_))))))⟩
  have key : ℓ ^ t.sup N • s = 0 := Weil.eq_zero_of_vanishesAt fun P ↦ by
    obtain ⟨z, hz, hP⟩ := q.unop.exists_value P
    let Q : GeometricPoint S F := ⟨q.unop, z, hz⟩
    obtain ⟨g⟩ := hx.nonempty_lisseHom (F := F) q.unop
    obtain ⟨y, hy, hy'⟩ := ht (spectrumMap g Q.prime)
    obtain ⟨r, f, hf, hQ, h⟩ := hN y m Q g hy' s
    have h₁ := ((PrimeSpectrum.le_iff_specializes P Q.prime).1 fun a ha ↦ hP a ha).mem_open
      (isOpenMap_spectrumMap hf).isOpen_range hQ
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' (t.le_sup (f := N) hy)
    refine ⟨r, f, hf, h₁, ?_⟩
    rw [hc, pow_add, mul_smul, map_nsmul]
    exact (congrArg (ℓ ^ c • ·) h).trans (smul_zero _)
  exact key

/-- A map between uniform Weil systems is torsion, if its maps of the stalks at the points over
finite fields are. -/
theorem exists_smul_eq_zero_of_isUniform [IsNoetherianRing R] {A B : WeilSystem S F R}
    (hA : IsUniform A.obj.a) (hB : IsUniform B.obj.a) (hx : IsAtlas x) {ℓ : ℕ} (f : A ⟶ B)
    (h : ∀ (P : GeometricPoint S F) (n : ℕ) (_ : frobeniusPoint^[n] P.toPoint ≅ P.toPoint),
      n ≠ 0 → ∃ N : ℕ, ∀ m, ℓ ^ N • (memberStalk P.toPoint m).map f = 0) :
    ∃ N : ℕ, ℓ ^ N • f = 0 := by
  have hV : uniformSystem S F R (Abelian.image f) := prop_image f hA hB
  obtain ⟨N, hN⟩ := exists_smul_id_eq_zero hV hx (ℓ := ℓ) fun P n i hn ↦ by
    obtain ⟨N, hN⟩ := h P n i hn
    refine ⟨N, fun m ↦ ?_⟩
    rw [← cancel_epi ((memberStalk P.toPoint m).map (Abelian.factorThruImage f)),
      ← cancel_mono ((memberStalk P.toPoint m).map (Abelian.image.ι f)), comp_zero, zero_comp,
      Preadditive.comp_nsmul, Category.comp_id, Preadditive.nsmul_comp, ← Functor.map_comp,
      Abelian.image.fac, hN]
  refine ⟨N, ?_⟩
  rw [← Abelian.image.fac f, ← Category.id_comp (Abelian.image.ι f), ← Preadditive.comp_nsmul,
    ← Preadditive.nsmul_comp, hN, zero_comp, comp_zero]

end WebsterWilliamson
