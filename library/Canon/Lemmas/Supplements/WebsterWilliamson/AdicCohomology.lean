import Canon.Lemmas.Supplements.WebsterWilliamson.OrthogonalComplexes
import Canon.Lemmas.Supplements.WebsterWilliamson.TorsionResolutions

/-!
# The top cohomology of a complex without maps to null complexes

A complex of modules over the rings `O / ℓ ^ m` without maps to the complexes whose cohomology is
zero in the sense of Artin and Rees has an adic system as its top cohomology.

## Main result

* `Supplements.WebsterWilliamson.isConstructible_of_isLE`
-/

open CategoryTheory DerivedCategory Limits Opposite Pretriangulated WebsterWilliamson
  FurtherNotions.WebsterWilliamson QuotientStack

noncomputable section

namespace Supplements.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} {H N : Adic.ModuleSystem S F E}

/-- The maps from the later members. -/
theorem bijective_transitionMap_comp
    (h : Function.Bijective fun f : H ⟶ N ↦ f ≫ (toDelayModule S F E).app N) :
    Function.Bijective fun f : H ⟶ N ↦ (transitionMap S F _ 1).app H.obj ≫ f.hom := by
  have h₁ (f : H ⟶ N) : f ≫ (toDelayModule S F E).app N =
      ObjectProperty.homMk (toDelay ((transitionMap S F _ 1).app H.obj ≫ f.hom)) :=
    ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext
      (delay.hom_ext fun m ↦ (f.hom.hom.f.naturality (homOfLE m.le_succ).op).symm)))
  have h₂ {g g' : (laterMembers S F _ 1).obj H.obj ⟶ N.obj} (e : toDelay g = toDelay g') :
      g = g' :=
    ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext (NatTrans.ext (funext fun m ↦
      congr(($e).hom.f.app (op (m.unop + 1))))))
  let d (g : (laterMembers S F _ 1).obj H.obj ⟶ N.obj) : H ⟶ (delayModule S F E).obj N :=
    ObjectProperty.homMk (toDelay g)
  refine ⟨fun f g e ↦ h.1 ((h₁ f).trans ((congrArg d e).trans (h₁ g).symm)), fun g ↦ ?_⟩
  obtain ⟨f, hf⟩ := h.2 (d g)
  exact ⟨f, h₂ congr(($((h₁ f).symm.trans hf)).hom)⟩

/-- If the maps from a system of modules do not change under delays, then it is an adic system. -/
theorem isAdicSystem_of_bijective
    (h : ∀ N, Function.Bijective fun f : H ⟶ N ↦ f ≫ (toDelayModule S F E).app N) :
    IsAdicSystem ℓ H.obj.obj.a := fun m ↦ by
  replace h N := bijective_transitionMap_comp (h N)
  obtain ⟨Q, q, w, hq, hQ⟩ := exists_exact (τ := scaledSystemMap S F _ ℓ)
    (i := (Adic.IsModule ℓ).ι) (fun X hX ↦ ⟨⟨X, scaledSystemMap_app_eq_zero_iff.1 hX⟩, ⟨.refl _⟩⟩)
      ((laterMembers S F _ 1).obj H.obj)
  let q : (laterMembers S F _ 1).obj H.obj ⟶ Q.obj := q
  let t := (transitionMap S F _ 1).app H.obj
  have ht : (scaledSystemMap S F _ ℓ).app ((laterMembers S F _ 1).obj H.obj) ≫ t = 0 :=
    ((scaledSystemMap S F _ ℓ).naturality t).symm.trans
      ((congrArg (_ ≫ ·) (scaledSystemMap_app_eq_zero H)).trans comp_zero)
  let c : Q.obj ⟶ H.obj := hQ.desc t ht
  have hc : q ≫ c = t := hQ.g_desc t ht
  obtain ⟨g, hg⟩ := (h Q).2 q
  have hg : t ≫ g.hom = q := hg
  have hcg : c ≫ g.hom = 𝟙 Q.obj := (cancel_epi q).1 ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ g.hom) hc).trans (hg.trans (Category.comp_id q).symm)))
  have hgc : g.hom ≫ c = 𝟙 H.obj := congr(($((h H).1 (a₁ := g ≫ ObjectProperty.homMk c)
    (a₂ := 𝟙 H) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c) hg).trans
      (hc.trans (Category.comp_id t).symm))))).hom)
  let M := member (R := IntegerRing E) (S := S) (F := F) (op m)
  have hm := hQ.map M
  have : Epi ((ShortComplex.mk _ _ w).map M).g := inferInstanceAs (Epi (M.map q))
  let e : M.obj Q.obj ≅ M.obj H.obj := M.mapIso ⟨c, g.hom, hcg, hgc⟩
  have he : M.map q ≫ e.hom = M.map t := (M.map_comp q c).symm.trans (congrArg M.map hc)
  exact ⟨(M.map_comp _ t).symm.trans ((congrArg M.map ht).trans (M.map_zero _ _)),
    ⟨hm.gIsCokernel.ofIsoColimit (Cofork.ext e he)⟩⟩

/-- The kernel of the transition maps is zero in the sense of Artin and Rees. -/
theorem nullModule_of_mono {i : H ⟶ N} (hi : Mono i) (h : i ≫ (toDelayModule S F E).app N = 0) :
    nullModule S F E H := ⟨1, fun m ↦ by
  have := (moduleMember S F E (op m)).map_mono i
  exact (cancel_mono ((moduleMember S F E (op m)).map i)).1
    ((i.hom.hom.f.naturality (homOfLE m.le_succ).op).trans
      (congr(($h).hom.hom.f.app (op (m + 1))).trans zero_comp.symm))⟩

/-- The cokernel of the transition maps is zero in the sense of Artin and Rees. -/
theorem nullModule_of_epi {p : (delayModule S F E).obj N ⟶ H} (hp : Epi p)
    (h : (toDelayModule S F E).app N ≫ p = 0) : nullModule S F E H := ⟨1, fun m ↦ by
  have := (moduleMember S F E (op (m + 1))).map_epi p
  refine (cancel_epi ((moduleMember S F E (op (m + 1))).map p)).1
    ((p.hom.hom.f.naturality (homOfLE m.le_succ).op).symm.trans (Eq.trans ?_ comp_zero.symm))
  obtain _ | m := m
  · exact (congrArg (· ≫ p.hom.hom.f.app (op 0)) ((isZero_zero (Sheaf (lisseEtaleTopology S F)
      (ModuleCat.{0} _))).eq_of_tgt _ 0)).trans zero_comp
  · exact (congrArg (· ≫ p.hom.hom.f.app (op (m + 1))) (delay.map_succ m)).trans
      congr(($h).hom.hom.f.app (op (m + 1)))⟩


/-- The top cohomology of a complex without maps to the complexes whose cohomology is zero in the
sense of Artin and Rees is a constructible `ℓ`-adic sheaf, if its members are constructible. -/
theorem isConstructible_of_isLE {K K' : Plus (Adic.ModuleSystem S F E)}
    (hK : (nullComplex S F E).leftOrthogonal K) {i : K' ⟶ K}
    {p : K ⟶ (Plus.singleFunctor _ 0).obj H} {δ} (hT : Triangle.mk i p δ ∈ distTriang _)
    (hK' : K'.IsLE (-1)) (hH : constructibleMembers S F _ H.obj) :
    Weil.IsConstructible ℓ H.obj.obj.a :=
  isConstructible_iff.2 ⟨hH, isAdicSystem_of_bijective fun _ ↦ bijective_comp_of_isLE hK hT hK'
    (nullModule_of_mono inferInstance (kernel.condition _))
      (nullModule_of_epi inferInstance (cokernel.condition _))⟩

end Supplements.WebsterWilliamson
