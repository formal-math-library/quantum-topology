import Canon.Models.SingularCupGraded
import Mathlib.Algebra.Homology.ConcreteCategory


universe u

noncomputable section

open CategoryTheory Opposite TopPair AlgebraicTopology Simplicial SingularExcision
  SingularCohomology

namespace SingularCup

namespace Connecting

variable (R : Type u) [CommRing R]

abbrev K (Q : TopPair.{u}) : HomologicalComplex (ModuleCat.{u} R) (ComplexShape.down ℕ).symm :=
  (cochainFunctor R (ModuleCat.of R R)).obj (op Q)

def evP (Q : TopPair.{u}) (n : ℕ) (φ : (K R Q).X n) : (TopCat.toSSet.obj Q.fst) _⦋n⦌ → R :=
  fun σ => ((TopCat.toSSet.obj Q.fst).ιChainComplex σ ≫ (relπ R Q).f n ≫
    (show ((chainFunctor R).obj Q).X n ⟶ ModuleCat.of R R from φ)).hom 1

theorem evP_injective (Q : TopPair.{u}) (n : ℕ) : Function.Injective (evP R Q n) := by
  intro φ ψ h
  have : Epi (relπ R Q) := ⟨fun _ _ e => Limits.coequalizer.hom_ext e⟩
  have : Epi ((relπ R Q).f n) := inferInstance
  change (show ((chainFunctor R).obj Q).X n ⟶ ModuleCat.of R R from φ) = ψ
  refine (cancel_epi ((relπ R Q).f n)).1 (SSet.chainComplex_hom_ext fun σ => ?_)
  exact ModuleCat.hom_ext (LinearMap.ext_ring (congrFun h σ))

theorem coboundary_evP (Q : TopPair.{u}) (n : ℕ) (φ : (K R Q).X n) :
    singularCochainCoboundary R R Q.fst n (evP R Q n φ) =
      (-1 : ℤ) ^ n • evP R Q (n + 1) (((K R Q).d n (n + 1)).hom φ) := by
  have key (σ : (TopCat.toSSet.obj Q.fst) _⦋n + 1⦌) :
      evP R Q (n + 1) (((K R Q).d n (n + 1)).hom φ) σ =
        ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) •
          evP R Q n φ ((TopCat.toSSet.obj Q.fst).δ i σ) := by
    change ((TopCat.toSSet.obj Q.fst).ιChainComplex σ ≫ (relπ R Q).f (n + 1) ≫
      ((chainFunctor R).obj Q).d (n + 1) n ≫
        (show ((chainFunctor R).obj Q).X n ⟶ ModuleCat.of R R from φ)).hom 1 = _
    have e : (relπ R Q).f (n + 1) ≫ ((chainFunctor R).obj Q).d (n + 1) n ≫
        (show ((chainFunctor R).obj Q).X n ⟶ ModuleCat.of R R from φ) =
        ((TopCat.singularChainComplex R).obj Q.fst).d (n + 1) n ≫ (relπ R Q).f n ≫
        (show ((chainFunctor R).obj Q).X n ⟶ ModuleCat.of R R from φ) := by
      rw [← Category.assoc, (relπ R Q).comm, Category.assoc]
    erw [e, ← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp, ModuleCat.hom_sum,
      LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    erw [Preadditive.zsmul_comp]
    rfl
  funext σ
  rw [Pi.smul_apply, key σ]
  simp only [singularCochainCoboundary, LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply,
    Finset.sum_apply, LinearMap.funLeft_apply]
  rfl

theorem evP_eq_ev (Q : TopPair.{u}) (n : ℕ) (φ : (K R Q).X n) :
    evP R Q n φ = ev R R Q.fst (Set.range Q.map) n
      ((((cochainFunctor R (ModuleCat.of R R)).map (pairIso Q).inv.op).f n).hom φ) := by
  funext σ
  change _ = (gen R Q.fst (Set.range Q.map) n σ ≫ ((chainFunctor R).map (pairIso Q).inv).f n ≫
    (show ((chainFunctor R).obj Q).X n ⟶ ModuleCat.of R R from φ)).hom 1
  have e2 : (relπ R (TopPair.ofSubset (Set.range Q.map))).f n ≫
      ((chainFunctor R).map (pairIso Q).inv).f n = (relπ R Q).f n := by
    rw [← HomologicalComplex.comp_f, relπ_map]
    change ((TopCat.singularChainComplex R).map (𝟙 _) ≫ relπ R Q).f n = _
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  rw [gen, Category.assoc]
  erw [← Category.assoc ((proj R _ _).f n), e2]
  rfl

theorem evP_mem (Q : TopPair.{u}) (n : ℕ) (φ : (K R Q).X n) :
    evP R Q n φ ∈ relativeSingularCochains R R Q.fst {Set.range Q.map} n := by
  rw [evP_eq_ev]
  exact ev_mem R R Q.fst _ n _

theorem pairEquiv_π (Q : TopPair.{u}) (n : ℕ) (z : (K R Q).cycles n)
    (w : relativeSingularCocycles R R Q.fst {Set.range Q.map} n)
    (hw : w.1 = evP R Q n (((K R Q).iCycles n).hom z)) :
    pairEquiv R Q n (show (cohomology R (ModuleCat.of R R) (Int.ofNat n)).obj (op Q) from
      ((K R Q).homologyπ n).hom z) = Submodule.Quotient.mk w := by
  rw [pairEquiv_apply]
  change agree R R Q.fst (Set.range Q.map) n ((HomologicalComplex.homologyMap
    ((cochainFunctor R (ModuleCat.of R R)).map (pairIso Q).inv.op) n).hom
      (((K R Q).homologyπ n).hom z)) = _
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.homologyπ_naturality,
    ConcreteCategory.comp_apply, agree_homologyπ, cyclesToRel_apply]
  congr 1
  refine Subtype.ext (hw ▸ ?_)
  have e := congrArg (fun g => ModuleCat.Hom.hom g z) (HomologicalComplex.cyclesMap_i
    ((cochainFunctor R (ModuleCat.of R R)).map (pairIso Q).inv.op) n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e
  change ev R R Q.fst (Set.range Q.map) n _ = _
  erw [e]
  exact (evP_eq_ev R Q n _).symm

theorem evP_f (P : TopPair.{u}) (k : ℕ) (φ : (K R P).X k) :
    evP R (incl.obj P.fst) k (((pairCoseq R (ModuleCat.of R R) P).f.f k).hom φ) =
      evP R P k φ := by
  funext σ
  change ((TopCat.toSSet.obj P.fst).ιChainComplex σ ≫ (relπ R (incl.obj P.fst)).f k ≫
    ((chainFunctor R).map (j P)).f k ≫
      (show ((chainFunctor R).obj P).X k ⟶ ModuleCat.of R R from φ)).hom 1 = _
  have e : (relπ R (incl.obj P.fst)).f k ≫ ((chainFunctor R).map (j P)).f k =
      (relπ R P).f k := by
    rw [← HomologicalComplex.comp_f, relπ_map]
    change ((TopCat.singularChainComplex R).map (𝟙 _) ≫ relπ R P).f k = _
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  erw [← Category.assoc ((relπ R (incl.obj P.fst)).f k), e]
  rfl

theorem evP_g (P : TopPair.{u}) (k : ℕ) (φ : (K R (incl.obj P.fst)).X k) :
    evP R (incl.obj P.snd) k (((pairCoseq R (ModuleCat.of R R) P).g.f k).hom φ) =
      LinearMap.funLeft R R ((TopCat.toSSet.map P.map).app (op ⦋k⦌))
        (evP R (incl.obj P.fst) k φ) := by
  funext σ
  change ((TopCat.toSSet.obj P.snd).ιChainComplex σ ≫ (relπ R (incl.obj P.snd)).f k ≫
    ((chainFunctor R).map (incl.map P.map)).f k ≫
      (show ((chainFunctor R).obj (incl.obj P.fst)).X k ⟶ ModuleCat.of R R from φ)).hom 1 = _
  have e : (relπ R (incl.obj P.snd)).f k ≫ ((chainFunctor R).map (incl.map P.map)).f k =
      ((TopCat.singularChainComplex R).map P.map).f k ≫ (relπ R (incl.obj P.fst)).f k := by
    rw [← HomologicalComplex.comp_f, relπ_map]
    rfl
  erw [← Category.assoc ((relπ R (incl.obj P.snd)).f k), e, Category.assoc,
    SSet.ι_chainComplexMap_f_assoc]
  rfl

theorem exists_evP_incl (X : TopCat.{u}) (k : ℕ) (c : (TopCat.toSSet.obj X) _⦋k⦌ → R) :
    ∃ φ : (K R (incl.obj X)).X k, evP R (incl.obj X) k φ = c := by
  let D : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).X k ⟶ ModuleCat.of R R :=
    Limits.Cofan.IsColimit.desc
      ((TopCat.toSSet.obj X).isColimitChainComplexXCofan (ModuleCat.of R R) k)
      fun σ => ModuleCat.ofHom (LinearMap.toSpanSingleton R R (c σ))
  refine ⟨(show ((chainFunctor R).obj (incl.obj X)).X k ⟶ ModuleCat.of R R from
    (absIso R X).inv.f k ≫ D), funext fun σ => ?_⟩
  have e : (relπ R (incl.obj X)).f k ≫ (absIso R X).inv.f k = 𝟙 _ := by
    rw [← HomologicalComplex.comp_f]
    exact congrArg (fun g => HomologicalComplex.Hom.f g k) (absIso R X).hom_inv_id
  change ((TopCat.toSSet.obj X).ιChainComplex σ ≫ (relπ R (incl.obj X)).f k ≫
    (absIso R X).inv.f k ≫ D).hom 1 = c σ
  erw [← Category.assoc ((relπ R (incl.obj X)).f k), e, Category.id_comp,
    Limits.Cofan.IsColimit.fac]
  simp

theorem evP_zero (Q : TopPair.{u}) (n : ℕ) : evP R Q n 0 = 0 := by
  funext σ
  change ((TopCat.toSSet.obj Q.fst).ιChainComplex σ ≫ (relπ R Q).f n ≫ 0).hom 1 = 0
  erw [Limits.comp_zero]
  rfl

theorem d_eq_zero_iff (Q : TopPair.{u}) (n : ℕ) (φ : (K R Q).X n) :
    ((K R Q).d n (n + 1)).hom φ = 0 ↔ singularCochainCoboundary R R Q.fst n (evP R Q n φ) = 0 := by
  rw [coboundary_evP, neg_one_pow_smul_eq_zero_iff]
  constructor
  · intro h
    rw [h, evP_zero]
  · intro h
    exact evP_injective R Q (n + 1) (h.trans (evP_zero R Q (n + 1)).symm)

theorem pairEquiv_δ (P : TopPair.{u}) (q : ℕ) (z₃ : (K R (incl.obj P.snd)).cycles q)
    (w₂ : (K R (incl.obj P.fst)).X q)
    (h₂ : ((K R (incl.obj P.snd)).iCycles q).hom z₃ =
      ((pairCoseq R (ModuleCat.of R R) P).g.f q).hom w₂)
    : ∃ w : relativeSingularCocycles R R P.fst {Set.range P.map} (q + 1),
      w.1 = (-1 : ℤ) ^ q •
        singularCochainCoboundary R R P.fst q (evP R (incl.obj P.fst) q w₂) ∧
    pairEquiv R P (q + 1) (((SingularCohomology.δ R (ModuleCat.of R R) (Int.ofNat q)).app
      (op P)).hom (show (cohomology R (ModuleCat.of R R) (Int.ofNat q)).obj
        (op (incl.obj P.snd)) from ((K R (incl.obj P.snd)).homologyπ q).hom z₃)) =
      Submodule.Quotient.mk w := by
  have hS := pairCoseq_shortExact R (ModuleCat.of R R) P
  have hx₃ : ((K R (incl.obj P.snd)).d q (q + 1)).hom
      (((K R (incl.obj P.snd)).iCycles q).hom z₃) = 0 := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.iCycles_d]
    rfl
  have hg : ((pairCoseq R (ModuleCat.of R R) P).g.f (q + 1)).hom
      (((pairCoseq R (ModuleCat.of R R) P).X₂.d q (q + 1)).hom w₂) = 0 :=
    (congrArg (fun φ => ModuleCat.Hom.hom φ w₂)
      (HomologicalComplex.Hom.comm (pairCoseq R (ModuleCat.of R R) P).g q (q + 1))).symm.trans
      ((congrArg (fun y => ((K R (incl.obj P.snd)).d q (q + 1)).hom y) h₂.symm).trans hx₃)
  have hex := function_exact_of_exact R _
    ((hS.map_of_exact (HomologicalComplex.eval _ _ (q + 1))).exact)
  obtain ⟨w₁, hw₁⟩ := (hex _).1 hg
  have hz : z₃ = (pairCoseq R (ModuleCat.of R R) P).X₃.cyclesMk
      (((K R (incl.obj P.snd)).iCycles q).hom z₃) (q + 1)
      ((ComplexShape.down ℕ).symm.next_eq' rfl) hx₃ := by
    apply (ModuleCat.mono_iff_injective ((K R (incl.obj P.snd)).iCycles q)).1 inferInstance
    exact (HomologicalComplex.i_cyclesMk (K := (pairCoseq R (ModuleCat.of R R) P).X₃)
      (((K R (incl.obj P.snd)).iCycles q).hom z₃) (q + 1) _ hx₃).symm
  have e2 : evP R P (q + 1) w₁ = (-1 : ℤ) ^ q •
      singularCochainCoboundary R R P.fst q (evP R (incl.obj P.fst) q w₂) := by
    refine (evP_f R P (q + 1) w₁).symm.trans
      ((congrArg (evP R (incl.obj P.fst) (q + 1)) hw₁).trans ?_)
    refine Eq.trans ?_ (congrArg (fun f => (-1 : ℤ) ^ q • f)
      (coboundary_evP R (incl.obj P.fst) q w₂)).symm
    simp only [smul_smul, ← mul_pow, mul_neg, mul_one, neg_neg, one_pow, one_smul]
    rfl
  have hd₁ := hS.d_eq_zero_of_f_eq_d_apply q (q + 1) w₂ w₁ hw₁ (q + 2)
  refine ⟨⟨evP R P (q + 1) w₁, evP_mem R P (q + 1) w₁,
    LinearMap.mem_ker.2 ((d_eq_zero_iff R P (q + 1) w₁).1 hd₁)⟩, e2, ?_⟩
  have key := hS.δ_apply q (q + 1) rfl _ hx₃ w₂ h₂.symm w₁ hw₁ (q + 2)
    ((ComplexShape.down ℕ).symm.next_eq' rfl)
  change pairEquiv R P (q + 1) ((forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).map
    (hS.δ q (q + 1) rfl) ((forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).map
      ((pairCoseq R (ModuleCat.of R R) P).X₃.homologyπ q) z₃)) = _
  rw [hz]
  erw [key]
  exact pairEquiv_π R P (q + 1) _ _ (congrArg (evP R P (q + 1))
    (HomologicalComplex.i_cyclesMk (K := (pairCoseq R (ModuleCat.of R R) P).X₁) _ _ _ _).symm)

theorem cupRel_mk_eq (X : TopCat.{u}) (B A : Set X) (p q : ℕ)
    (z : relativeSingularCocycles R R X {B} p) (w : relativeSingularCocycles R R X {A} q)
    (v : relativeSingularCocycles R R X {A} (p + q)) (hv : v.1 = singularCupProduct X z.1 w.1) :
    cupRel R X B A p q (Submodule.Quotient.mk z) (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk v :=
  congrArg Submodule.Quotient.mk (Subtype.ext hv.symm)

theorem coboundary_funLeft {X Y : TopCat.{u}} (f : X ⟶ Y) (k : ℕ)
    (c : (TopCat.toSSet.obj Y) _⦋k⦌ → R) :
    singularCochainCoboundary R R X k
        (LinearMap.funLeft R R ((TopCat.toSSet.map f).app (op ⦋k⦌)) c) =
      LinearMap.funLeft R R ((TopCat.toSSet.map f).app (op ⦋k + 1⦌))
        (singularCochainCoboundary R R Y k c) := by
  ext σ
  simp only [singularCochainCoboundary, LinearMap.smul_apply, LinearMap.sum_apply,
    Finset.sum_apply, LinearMap.funLeft_apply, Pi.smul_apply, NatTrans.naturality_apply]

theorem coboundary_evP_iCycles (Q : TopPair.{u}) (j : ℕ) (z : (K R Q).cycles j) :
    singularCochainCoboundary R R Q.fst j (evP R Q j (((K R Q).iCycles j).hom z)) = 0 :=
  (d_eq_zero_iff R Q j _).1 (by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.iCycles_d]
    rfl)

theorem evP_iCycles_mem (Q : TopPair.{u}) (j : ℕ) (z : (K R Q).cycles j) :
    evP R Q j (((K R Q).iCycles j).hom z) ∈
      relativeSingularCocycles R R Q.fst {Set.range Q.map} j :=
  ⟨evP_mem R Q j _, LinearMap.mem_ker.2 (coboundary_evP_iCycles R Q j z)⟩

end Connecting

variable (R : Type u) [CommRing R]

open Connecting in
theorem δ_mulZ (P : TopPair.{u}) {k n m : ℤ} (h : k + n = m) (h' : k + (n + 1) = m + 1)
    (x : (incl.op ⋙ cohomology R (ModuleCat.of R R) k).obj (op P.fst))
    (a : (incl.op ⋙ cohomology R (ModuleCat.of R R) n).obj (op P.snd)) :
    ((SingularCohomology.δ R (ModuleCat.of R R) m).app (op P)).hom
        (mulZ R P.snd h (((incl.op ⋙ cohomology R (ModuleCat.of R R) k).map P.map.op).hom x) a) =
      (k.negOnePow : ℤ) •
        relCupZ R P h' x (((SingularCohomology.δ R (ModuleCat.of R R) n).app (op P)).hom a) := by
  rcases n with q | q
  swap
  · have : Subsingleton ((incl.op ⋙ cohomology R (ModuleCat.of R R) (Int.negSucc q)).obj
        (op P.snd)) := subsingleton_cohomology_of_neg R (ModuleCat.of R R) (Int.negSucc_lt_zero q)
        (op (incl.obj P.snd))
    rw [Subsingleton.elim a 0, δ_negSucc]
    change _ = (k.negOnePow : ℤ) • relCupZ R P h' x 0
    rw [map_zero, map_zero, smul_zero]
    exact map_zero _
  rcases k with p | p
  swap
  · change ((SingularCohomology.δ R (ModuleCat.of R R) m).app (op P)).hom 0 =
      ((Int.negSucc p).negOnePow : ℤ) • (0 : _ →+ _) _
    rw [map_zero, AddMonoidHom.zero_apply, smul_zero]
  subst h
  have hπ (Q : TopPair.{u}) (j : ℕ) : Function.Surjective ((K R Q).homologyπ j).hom :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  obtain ⟨zx, rfl⟩ := hπ (incl.obj P.fst) p x
  obtain ⟨za, rfl⟩ := hπ (incl.obj P.snd) q a
  have hS := pairCoseq_shortExact R (ModuleCat.of R R) P
  have := hS.epi_g
  have hgs (j : ℕ) : Function.Surjective ((pairCoseq R (ModuleCat.of R R) P).g.f j).hom :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  obtain ⟨w₂, hw₂⟩ := hgs q (((K R (incl.obj P.snd)).iCycles q).hom za)
  have hZ := coboundary_evP_iCycles R (incl.obj P.fst) p zx
  have hCt : evP R (incl.obj P.snd) q (((K R (incl.obj P.snd)).iCycles q).hom za) =
      LinearMap.funLeft R R ((TopCat.toSSet.map P.map).app (op ⦋q⦌))
        (evP R (incl.obj P.fst) q w₂) :=
    (congrArg (evP R (incl.obj P.snd) q) hw₂).symm.trans (evP_g R P q w₂)
  have hC := coboundary_evP_iCycles R (incl.obj P.snd) q za
  rw [hCt] at hC
  obtain ⟨w₂', hw₂'⟩ := exists_evP_incl R P.fst (p + q) (singularCupProduct P.fst
    (evP R (incl.obj P.fst) p (((K R (incl.obj P.fst)).iCycles p).hom zx))
    (evP R (incl.obj P.fst) q w₂))
  have hres : evP R (incl.obj P.snd) (p + q)
      (((pairCoseq R (ModuleCat.of R R) P).g.f (p + q)).hom w₂') =
      singularCupProduct P.snd (LinearMap.funLeft R R ((TopCat.toSSet.map P.map).app (op ⦋p⦌))
        (evP R (incl.obj P.fst) p (((K R (incl.obj P.fst)).iCycles p).hom zx)))
        (LinearMap.funLeft R R ((TopCat.toSSet.map P.map).app (op ⦋q⦌))
          (evP R (incl.obj P.fst) q w₂)) := by
    rw [evP_g, hw₂']
    exact funLeft_cup R P.map p q _ _
  have e1 : singularCochainCoboundary R R P.snd p
      (LinearMap.funLeft R R ((TopCat.toSSet.map P.map).app (op ⦋p⦌))
        (evP R (incl.obj P.fst) p (((K R (incl.obj P.fst)).iCycles p).hom zx))) = 0 := by
    refine (coboundary_funLeft R P.map p _).trans ?_
    erw [hZ]
    exact map_zero _
  have hd' : ((K R (incl.obj P.snd)).d (p + q) (p + q + 1)).hom
      (((pairCoseq R (ModuleCat.of R R) P).g.f (p + q)).hom w₂') = 0 := by
    refine (d_eq_zero_iff R (incl.obj P.snd) (p + q) _).2 ?_
    rw [hres]
    funext σ
    refine (coboundary_cup R P.snd p q _ _ σ).trans ?_
    erw [e1, hC]
    simp [singularCupProduct]
    exact mul_zero _
  let z₃ := (K R (incl.obj P.snd)).cyclesMk
    (((pairCoseq R (ModuleCat.of R R) P).g.f (p + q)).hom w₂') (p + q + 1)
    ((ComplexShape.down ℕ).symm.next_eq' rfl) hd'
  have hz₃ : ((K R (incl.obj P.snd)).iCycles (p + q)).hom z₃ =
      ((pairCoseq R (ModuleCat.of R R) P).g.f (p + q)).hom w₂' :=
    HomologicalComplex.i_cyclesMk (K := K R (incl.obj P.snd)) _ _ _ _
  obtain ⟨vL, hvL, hδL⟩ := pairEquiv_δ R P (p + q) z₃ w₂' hz₃
  obtain ⟨va, hva, hδa⟩ := pairEquiv_δ R P q za w₂ hw₂.symm
  have memZY : LinearMap.funLeft R R ((TopCat.toSSet.map P.map).app (op ⦋p⦌))
      (evP R (incl.obj P.fst) p (((K R (incl.obj P.fst)).iCycles p).hom zx)) ∈
        relativeSingularCocycles R R P.snd {absSet P.snd} p :=
    ⟨(evP_g R P p _) ▸ evP_mem R (incl.obj P.snd) p _, LinearMap.mem_ker.2 e1⟩
  have hy : mulZ R P.snd (m := Int.ofNat q) rfl
      (((incl.op ⋙ cohomology R (ModuleCat.of R R) (Int.ofNat p)).map P.map.op).hom
        (((K R (incl.obj P.fst)).homologyπ p).hom zx))
      (((K R (incl.obj P.snd)).homologyπ q).hom za) =
      (show (incl.op ⋙ cohomology R (ModuleCat.of R R) (Int.ofNat p + Int.ofNat q)).obj
        (op P.snd) from ((K R (incl.obj P.snd)).homologyπ (p + q)).hom z₃) := by
    apply (absEquiv R P.snd (p + q)).injective
    refine (pairEquiv_relCupZ R (incl.obj P.snd) p q rfl _ _).trans ?_
    have e3 := pairEquiv_natural R _ _ (incl.map P.map) p
      (((K R (incl.obj P.fst)).homologyπ p).hom zx)
    erw [e3, pairEquiv_π R (incl.obj P.fst) p zx ⟨_, evP_iCycles_mem R _ p zx⟩ rfl,
      pairEquiv_π R (incl.obj P.snd) q za ⟨_, evP_iCycles_mem R _ q za⟩ rfl,
      pairEquiv_π R (incl.obj P.snd) (p + q) z₃ ⟨_, evP_iCycles_mem R _ (p + q) z₃⟩ rfl]
    refine cupRel_mk_eq R _ _ _ p q ⟨_, memZY⟩ _ _ ?_
    exact (congrArg (evP R (incl.obj P.snd) (p + q)) hz₃).trans
      (hres.trans (congrArg (singularCupProduct P.snd _) hCt.symm))
  rw [hy]
  apply (pairEquiv R P (p + q + 1)).injective
  erw [hδL, map_zsmul, pairEquiv_relCupZ R P p (q + 1) h',
    pairEquiv_π R (incl.obj P.fst) p zx ⟨_, evP_iCycles_mem R _ p zx⟩ rfl, hδa]
  have memv := cup_mem_cocycles R P.fst (absSet P.fst) (Set.range P.map) p (q + 1) _
    (evP_iCycles_mem R _ p zx) _ va.2
  erw [cupRel_mk_eq R P.fst (absSet P.fst) (Set.range P.map) p (q + 1)
    ⟨_, evP_iCycles_mem R (incl.obj P.fst) p zx⟩ va ⟨_, memv⟩ rfl]
  rw [← Submodule.Quotient.mk_smul]
  congr 1
  apply Subtype.ext
  change vL.1 = ((Int.ofNat p).negOnePow : ℤ) • singularCupProduct P.fst
    (evP R (incl.obj P.fst) p (((K R (incl.obj P.fst)).iCycles p).hom zx)) va.1
  rw [hvL, hva, hw₂']
  funext σ
  rw [Pi.smul_apply, Pi.smul_apply]
  have hZ' : ∀ y, singularCochainCoboundary R R P.fst p
      (evP R (incl.obj P.fst) p (((K R (incl.obj P.fst)).iCycles p).hom zx)) y = 0 :=
    fun y => congrFun hZ y
  erw [coboundary_cup R P.fst p q, hZ']
  simp only [singularCupProduct, Pi.smul_apply, zero_mul, mul_zero, zero_add,
    zsmul_eq_mul, Int.ofNat_eq_natCast, Int.coe_negOnePow_natCast]
  push_cast
  ring

end SingularCup
