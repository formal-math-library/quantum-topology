import Canon.Lemmas.Supplements.WebsterWilliamson.ConstructibleMembers
import Canon.Lemmas.Supplements.WebsterWilliamson.FiniteAtlas
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Torsion

/-!
# Constructible sheaves are noetherian

## Main result

* `Supplements.WebsterWilliamson.exists_forall_comp_eq_zero`
-/

open CategoryTheory Limits Opposite WebsterWilliamson QuotientStack LisseEtale Weil

noncomputable section

namespace Supplements.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {R : Type} [CommRing R]
  {K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)}
  {L : ℕ → Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)}

/-- An increasing sequence of kernels of maps from a constructible sheaf is constant from some index
on, over a neighbourhood of a point in its closure. -/
theorem exists_vanishesAt (hK : constructibleSheaf S F R K) (hL : ∀ j, IsCartesian S F R (L j))
    {μ : ∀ j, K ⟶ L j} (hμ : ∀ i j, i ≤ j → ∃ ν, μ i ≫ ν = μ j) (p : LisseEtale S F)
    (y : PrimeSpectrum p.ring) : ∃ U, IsOpen U ∧ y ∈ U ∧ ∃ N, ∀ j ≥ N, ∀ {q : LisseEtale S F}
      (g : q ⟶ p) (P : PrimeSpectrum q.ring), spectrumMap g P ∈ closure {y} ∩ U →
        ∀ s : K.obj.obj (op q), (μ j).hom.app _ s = 0 → VanishesAt (L N) ((μ N).hom.app _ s) P := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  have hy := isIrreducible_singleton (x := y).closure
  obtain ⟨U, hU, ⟨T, hT⟩, h⟩ := hK.2 p (closure {y}) isClosed_closure hy
  obtain ⟨P, f, hf, hP, hP'⟩ := exists_point hU hT.2
  obtain ⟨V, hV, ⟨z, hz⟩, N, hN⟩ := h.exists_kernel_eq hf
    ⟨isClosed_closure.stableUnderSpecialization ((PrimeSpectrum.le_iff_specializes _ _).1 hP') hT.1,
      hP⟩ (fun j _ _ f ↦ hL j f) μ hμ
  refine ⟨U ∩ V, hU.inter hV, (specializes_iff_mem_closure.2 hz.1.1).mem_open (hU.inter hV)
    ⟨hz.1.2, hz.2⟩, N, fun j hj q g P hP s hs ↦ ?_⟩
  obtain ⟨Q, h, hh, hQ, hQ'⟩ := exists_point
    ((hU.inter hV).preimage (spectrumMap g).continuous) hP.2
  replace hQ' := (PrimeSpectrum.le_iff_specializes P (spectrumMap h Q.prime)).1 hQ'
  have h₁ : spectrumMap (h ≫ g) Q.prime ∈ closure {y} ∩ U ∩ V :=
    ⟨⟨isClosed_closure.stableUnderSpecialization (hQ'.map (spectrumMap g).continuous) hP.1, hQ.1⟩,
      hQ.2⟩
  have h₂ (i) : germ (L i) (𝟙 Q) ((L i).obj.map h.op ((μ i).hom.app _ s)) =
      Q.toPoint.sheafFiber.map (μ i) (germ K (𝟙 Q) (K.obj.map h.op s)) :=
    (congrArg (germ (L i) (𝟙 Q)) congr($((μ i).hom.naturality h.op) s).symm).trans (germ_app ..)
  have h₃ := hN j hj Q (h ≫ g) h₁ (germ K (𝟙 Q) (K.obj.map h.op s)) (by
    rw [← h₂, hs, map_zero, map_zero])
  rw [← h₂, germ_eq_zero_iff] at h₃
  exact hQ'.mem_open (isOpen_setOf_vanishesAt _) (vanishesAt_of_map hh h₃)

/-- Constructible sheaves are noetherian: an increasing sequence of kernels of maps from one is
constant from some index on. -/
theorem exists_forall_comp_eq_zero [S.IsAlgebraic] (hK : constructibleSheaf S F R K)
    (hL : ∀ j, IsCartesian S F R (L j)) {μ : ∀ j, K ⟶ L j}
    (hμ : ∀ i j, i ≤ j → ∃ ν, μ i ≫ ν = μ j) : ∃ N, ∀ j ≥ N,
      ∀ {X : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} (x : X ⟶ K),
        x ≫ μ j = 0 → x ≫ μ N = 0 := by
  obtain ⟨ι, _, p, hp⟩ := exists_finite_schemes S F
  have (i : ι) : IsNoetherianRing (p i).ring := by
    let := (p i).structureMap.toRingHom.toAlgebra
    have : Algebra.FiniteType F (p i).ring := (p i).finiteType
    exact Algebra.FiniteType.isNoetherianRing F (p i).ring
  choose U hU hU' N hN using fun i ↦ exists_vanishesAt hK hL hμ (p i)
  choose t ht using fun i ↦ exists_finset_mem_closure (hU i) (hU' i)
  let := Fintype.ofFinite ι
  refine ⟨Finset.univ.sup fun i ↦ (t i).sup (N i), fun j hj X x hx ↦ Sheaf.hom_ext (NatTrans.ext
    (funext fun q ↦ ModuleCat.hom_ext (LinearMap.ext fun s ↦ eq_zero_of_vanishesAt fun P ↦ ?_)))⟩
  obtain ⟨q', f, i, g, hf, P, rfl⟩ := hp q.unop P
  obtain ⟨y, hy, hy'⟩ := ht i (spectrumMap g P)
  have h : N i y ≤ Finset.univ.sup fun i ↦ (t i).sup (N i) :=
    ((t i).le_sup hy).trans (Finset.univ.le_sup (f := fun i ↦ (t i).sup (N i)) (Finset.mem_univ i))
  obtain ⟨ν, hν⟩ := hμ _ _ h
  let s' : X.obj.obj (op q') := X.obj.map f.op s
  have h₁ : (μ j).hom.app _ (x.hom.app _ s') = 0 := congr(($hx).hom.app (op q') s')
  have h₂ := (hN i y j (h.trans hj) g P hy' _ h₁).app ν
  refine vanishesAt_of_map hf ?_
  rwa [show ν.hom.app (op q') ((μ (N i y)).hom.app _ (x.hom.app _ s')) =
    (L _).obj.map f.op ((x ≫ μ _).hom.app q s) from congr(($hν).hom.app (op q')
      (x.hom.app _ s')).trans congr($((x ≫ μ _).hom.naturality f.op) s)] at h₂

end Supplements.WebsterWilliamson
