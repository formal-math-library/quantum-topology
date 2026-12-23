import Canon.Lemmas.MainEquivalence.HighestParts.BoundedRepresentations
import Canon.Lemmas.MainEquivalence.HighestParts.CoefficientAlgebra
import Canon.Lemmas.MainEquivalence.HighestParts.Exactness
import Canon.Lemmas.MainEquivalence.HighestParts.Existence
import Canon.Lemmas.MainEquivalence.HighestParts.Extension

/-!
# All representations of a Levi subgroup are twisted highest parts

Let `M` be the Levi subgroup of a dominant one-parameter group of a reductive group, and let `χ` be
a character of `M` that extends to a function which cuts out the open cell.  Each representation of
`M` is a highest part of a representation of the group, after a twist by a power of `χ`.  If it has
one weight, then the representation of the group has one degree.

## Main results

* `MainEquivalence.HighestPart.exists_functor_obj_iso`
* `MainEquivalence.HighestPart.exists_ofDegree_iso_tensorObj`
-/

open CategoryTheory MonoidalCategory HopfAlgebra FDComod SatakeTheory.Parabolic
  SatakeTheory.MainEquivalence WithConv
open scoped TensorProduct

noncomputable section

universe u

namespace FDComod

variable {k B : Type u} [Field k] [CommRing B] [Bialgebra k B]

/-- The product with a character. -/
def corestrictMulCharacterIso (U : FDComod.{u, u} k B) {x : B} (hx : IsGroupLikeElem k x) :
    corestrictObj (mulCharacter hx) U ≅ U ⊗ characterObj x hx :=
  isoOfLinearEquiv (M := corestrictObj (mulCharacter hx) U) (N := U ⊗ characterObj x hx)
    (TensorProduct.rid k U).symm (LinearMap.ext fun u => by
      have h (t : U ⊗[k] B) : mulTensor k U k B (t ⊗ₜ[k] ((1 : k) ⊗ₜ[k] x)) =
          (TensorProduct.rid k U).symm.toLinearMap.rTensor B
            ((LinearMap.mulRight k x).lTensor U t) := by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
        | tmul u b => simp [mulTensor_tmul]
      exact (tensorCoact_tmul U (characterObj x hx) u (1 : k)).trans (h _))

end FDComod

namespace MainEquivalence.HighestPart

section Degrees

variable {k H L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]
  {ψ : H →ₐc[k] AddMonoidAlgebra k ℤ} {j : H →ₐc[k] L} {ζ : L →ₐc[k] AddMonoidAlgebra k ℤ}

/-- The degree of a vector of the highest part is its weight. -/
theorem act_degreeCocharacter (hζ : ζ.comp j = ψ) {V : FDComod k (H ⊗[k] AddMonoidAlgebra k ℤ)}
    {v : V} (hv : v ∈ weightSpace (levelCocharacter ψ) V 0) (w : ℤ) :
    act (weightFunctional (degreeCocharacter k H) w) V v =
      act (weightFunctional ζ w) (corestrictObj (graphHom j 1).toCoalgHom V) v := by
  let α := weightFunctional (levelCocharacter ψ) 0
  have hα (φ : H ⊗[k] AddMonoidAlgebra k ℤ →ₗ[k] k) : act φ V v =
      act (toConv φ * toConv α).ofConv V v := by
    refine Eq.trans ?_ (LinearMap.congr_fun (act_comp_act φ α V) v)
    rw [LinearMap.comp_apply, act_weightFunctional_eq _ V hv, if_pos rfl]
  rw [act_corestrictObj]
  refine (hα _).trans (Eq.trans ?_ (hα _).symm)
  refine congrArg (fun φ => act φ V v) (TensorProduct.ext (LinearMap.ext fun a =>
    AddMonoidAlgebra.lhom_ext' fun m => LinearMap.ext_ring ?_))
  have h₁ (a : H) : weightFunctional (degreeCocharacter k H) w (a ⊗ₜ .single m 1) =
      (if m = w then Coalgebra.counit else 0 : H →ₗ[k] k) a :=
    LinearMap.congr_fun (weightFunctional_degreeCocharacter w m) a
  have h₂ (a : H) : α (a ⊗ₜ .single m 1) = weightFunctional ψ m a :=
    (weightFunctional_levelCocharacter a m 0).trans (by rw [zero_add])
  have h₃ (a : H) : (weightFunctional ζ w ∘ₗ (graphHom j 1).toCoalgHom.toLinearMap)
      (a ⊗ₜ .single m 1) = weightFunctional ψ w a :=
    (congrArg (weightFunctional ζ w) (graphHom_one_ofDegree a)).trans (by rw [← hζ]; rfl)
  refine (convMul_tmul_single h₁ h₂ a).trans (Eq.trans ?_ (convMul_tmul_single h₃ h₂ a).symm)
  refine Eq.trans ?_ (LinearMap.congr_fun (mul'_map_weightFunctional ψ w m) a).symm
  split_ifs with h h' h'
  · subst h
    exact congrArg (fun φ : WithConv (H →ₗ[k] k) => ofConv φ a) (one_mul (toConv _))
  · exact absurd h.symm h'
  · exact absurd h'.symm h
  · exact congrArg (fun φ : WithConv (H →ₗ[k] k) => ofConv φ a) (zero_mul (toConv _))

variable (D : HighestPart ψ j)

/-- **Highest parts of one weight** are highest parts of representations in one degree. -/
theorem exists_ofDegree_iso (hζ : ζ.comp j = ψ) (V : (levelRepresentations ψ).FullSubcategory)
    {w : ℤ} (hw : weightSpace ζ (D.functor.obj V) w = ⊤) : ∃ (U : FDComod k H)
      (hU : levelRepresentations ψ (corestrictObj (ofDegree k H w) U)),
        Nonempty (D.functor.obj ⟨_, hU⟩ ≅ D.functor.obj V) := by
  obtain ⟨U, i, r, hir, hri⟩ := exists_ofDegree_retract V.obj w
  have hU := levelRepresentations_of_injective i (Function.LeftInverse.injective fun x =>
    LinearMap.congr_fun (congrArg Hom.toLinearMap hir) x) V.property
  let P := levelRepresentations ψ
  let i' : (⟨_, hU⟩ : P.FullSubcategory) ⟶ V := P.homMk i
  let r' : V ⟶ (⟨_, hU⟩ : P.FullSubcategory) := P.homMk r
  refine ⟨U, hU, ⟨D.functor.map i', D.functor.map r', ?_, ?_⟩⟩
  · rw [← D.functor.map_comp, ← D.functor.map_id]
    exact congrArg _ (P.hom_ext hir)
  · rw [← D.functor.map_comp]
    refine hom_ext (LinearMap.ext fun x => D.injective V ?_)
    have h₁ := LinearMap.congr_fun (congrArg Hom.toLinearMap (D.incl.naturality (r' ≫ i'))) x
    have h₂ := act_degreeCocharacter hζ ((D.range_eq V).le ⟨x, rfl⟩) w
    have h₃ := LinearMap.congr_fun (act_comm (weightFunctional ζ w) (D.incl.app V)) x
    refine h₁.trans ((LinearMap.congr_fun hri _).trans (h₂.trans (h₃.symm.trans ?_)))
    refine congrArg (Hom.toLinearMap (D.incl.app V)) ?_
    exact (act_weightFunctional_eq ζ _ (hw ▸ Submodule.mem_top) w).trans (if_pos rfl)

end Degrees

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  {A L : Type u} [CommRing A] [HopfAlgebra k A] [CommRing L] [HopfAlgebra k L]
  {l : X →+ ℤ} {π : H →ₐc[k] A} {ι : A →ₐc[k] L}
  {ρ : L →ₐc[k] A} {ζ : L →ₐc[k] AddMonoidAlgebra k ℤ}
  [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Module.Free ℤ X] [Module.Finite ℤ X] {T : BorelTorus k H X}
  (hH : IsReductive k H) (hD : IsLeviDatum T.torus l π ι ρ ζ)
  (D : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus) (ι.comp π))

include hH hD

/-- **The representations of a Levi subgroup are highest parts** of representations of the group,
after a twist by a power of the character of a cell function. -/
theorem exists_functor_obj_iso {d : H} {g : GroupLike k (ParabolicFunctions T.torus l)}
    (hd : IsCellFunction T.torus l d g) (hg : IsGroupLikeElem k (ι (π d))) (U : FDComod k L) :
    ∃ n₀, ∀ n ≥ n₀, ∃ V,
      Nonempty (D.functor.obj V ≅ U ⊗ characterObj (ι (π d) ^ n) (hg.pow (n := n))) := by
  have hL := hD.isReductive hH
  have := hD.connectedSpace
  have := hD.finiteType
  have := full hH hD D
  have hs (M : FDComod k L) : IsActSemisimple M := hL.isActSemisimple M
  obtain ⟨⟨V, f, hf⟩, h⟩ := exists_injective_hom_of_isCellFunction hD D hd hg
  obtain ⟨S, _, _, i, F, _, e, hi, he, hr, hF, hF'⟩ :=
    exists_full_essSurj_corestrict D.functor hs (exists_fac D)
  have hg' : ι (π d) ∈ coeffAlgebra D.functor := Submodule.mem_iSup_of_mem V
    (SatakeCategory.coeffSpan_le_of_injective f hf (mem_coeffSpan_characterObj hg))
  obtain ⟨x, hx⟩ := hr.ge hg'
  obtain ⟨n₀, c, hc⟩ := exists_forall_map_eq (i := i) (g := x) (fun a => by
      obtain ⟨n, hn⟩ := exists_mul_pow_mem_coeffAlgebra D.functor hs hg hg' h a
      obtain ⟨b, hb⟩ := hr.ge hn
      exact ⟨n, b, hb.trans (congrArg (a * · ^ n) hx.symm)⟩)
    fun p : Fin _ × Fin _ => coeff U (Module.finBasis k U) p.1 p.2
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨N, ⟨j⟩⟩ := exists_corestrictObj_iso hi
    (corestrictObj (mulCharacter (hg.pow (n := n₀ + m))) U) (Module.finBasis k U)
    (fun p q => c (p, q) * x ^ m) fun p q => (map_mul i _ _).trans (by
      rw [hc, map_pow, map_pow, mul_assoc, ← pow_add]
      exact (congrArg (_ * · ^ (n₀ + m)) hx).trans
        (coeff_corestrictObj (mulCharacter (hg.pow (n := n₀ + m))) U _ p q).symm)
  exact ⟨F.objPreimage N, ⟨(e.app _).symm ≪≫
    (corestrict i.toCoalgHom).mapIso (F.objObjPreimageIso N) ≪≫ j ≪≫ corestrictMulCharacterIso U _⟩⟩

/-- **The representations of one weight** of a Levi subgroup are highest parts of representations of
the group in one degree, after a twist by a power of the character of a cell function. -/
theorem exists_ofDegree_iso_tensorObj {d : H} {g : GroupLike k (ParabolicFunctions T.torus l)}
    (hd : IsCellFunction T.torus l d g) (hg : IsGroupLikeElem k (ι (π d))) {m : ℤ}
    (hm : ζ (ι (π d)) = AddMonoidAlgebra.single m 1) {U : FDComod k L} {w : ℤ}
    (hU : weightSpace ζ U w = ⊤) : ∃ (n : ℕ) (V : FDComod k H)
      (hV : levelRepresentations _ (corestrictObj (ofDegree k H (w + n * m)) V)),
        Nonempty (D.functor.obj ⟨_, hV⟩ ≅ U ⊗ characterObj (ι (π d) ^ n) hg.pow) := by
  obtain ⟨n, h⟩ := exists_functor_obj_iso hH hD D hd hg U
  obtain ⟨V, ⟨e⟩⟩ := h n le_rfl
  obtain ⟨V', hV', ⟨e'⟩⟩ := D.exists_ofDegree_iso hD.comp_comp_eq V (w := w + n * m) (by
    have hm' : ζ (ι (π d) ^ n) = AddMonoidAlgebra.single (n * m) 1 := by
      rw [map_pow, hm, AddMonoidAlgebra.single_pow, one_pow, nsmul_eq_mul]
    refine eq_top_iff.2 fun x _ => ?_
    have h (t : U ⊗[k] k) :
        t ∈ weightSpace ζ (U ⊗ characterObj _ (hg.pow (n := n))) (w + n * m) := by
      induction t using TensorProduct.induction_on with
      | zero => exact zero_mem _
      | add a b ha hb => exact add_mem ha hb
      | tmul u c =>
        exact SatakeCategory.tmul_mem_weightSpace ζ (hU ▸ Submodule.mem_top)
          (mem_weightSpace.2 (congrArg (c ⊗ₜ[k] ·) hm'))
    have hx := SatakeCategory.map_mem_weightSpace ζ e.inv (h (Hom.toLinearMap e.hom x))
    rwa [← LinearMap.comp_apply, ← toLinearMap_comp, e.hom_inv_id] at hx)
  exact ⟨n, V', hV', ⟨e' ≪≫ e⟩⟩

end MainEquivalence.HighestPart

end
