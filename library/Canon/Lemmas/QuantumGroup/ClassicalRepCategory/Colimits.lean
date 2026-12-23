/-
Colimits of representations of a connected reductive group.
-/
import Canon.Lemmas.QuantumGroup.ClassicalRepCategory.Linear
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# Colimits in `Rep(G)`

The vector space of a colimit of objects of `Rep(G)` is the colimit of the vector spaces: the
enveloping algebra acts on it, because its elements act by natural maps.

* `hasColimits`: small colimits exist.
* `preservesColimits_forget`: they are computed on the underlying vector spaces.
* `isColimitOfForget`: a cocone is a colimit if it is one on the underlying vector spaces.
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace QuantumGroup.ClassicalRep

open ReductiveDatum.envelopingAlgebra

variable {I : Type u} [Fintype I] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [Field k] [CharZero k]
  {J : Type u} [Category.{u} J] {K : J ⥤ ClassicalRep G k}

section Colimit

variable (c : Cocone (K ⋙ forget))

/-- The linear map from an object of a diagram to the apex of a cocone on its vector spaces. -/
def leg (j : J) : (K.obj j).V →ₗ[k] c.pt :=
  (c.ι.app j).hom

/-- The legs of a cocone are compatible with the maps of the diagram on every vector. -/
theorem leg_map {i j : J} (f : i ⟶ j) (v : (K.obj i).V) : leg c j ((K.map f).1 v) = leg c i v :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (c.w f)) v

variable {c} (hc : IsColimit c)

include hc

/-- Two linear maps from a colimit that agree on the diagram are equal. -/
theorem linearMap_ext {M : Type u} [AddCommGroup M] [Module k M] {f g : c.pt →ₗ[k] M}
    (h : ∀ j v, f (leg c j v) = g (leg c j v)) : f = g :=
  ModuleCat.hom_ext_iff.1 (hc.hom_ext (W := ModuleCat.of k M) (f := ModuleCat.ofHom f)
    (f' := ModuleCat.ofHom g) fun j => ModuleCat.hom_ext (LinearMap.ext fun v => h j v))

/-- The vectors that come from the diagram span a colimit. -/
theorem iSup_range_leg : ⨆ j, LinearMap.range (leg c j) = ⊤ := by
  have h : (⨆ j, LinearMap.range (leg c j)).mkQ = 0 := linearMap_ext hc fun j v =>
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_iSup_of_mem j ⟨v, rfl⟩)
  rw [← Submodule.ker_mkQ (⨆ j, LinearMap.range (leg c j)), h, LinearMap.ker_zero]

/-- The enveloping algebra acts on a colimit of the vector spaces of objects of `Rep(G)`. -/
theorem exists_colimitRep : ∃ ρ : G.envelopingAlgebra k →ₐ[k] Module.End k c.pt,
    ∀ a j v, ρ a (leg c j v) = leg c j ((K.obj j).ρ a v) := by
  have h (a : G.envelopingAlgebra k) :
      ∃ b : Module.End k c.pt, ∀ j v, b (leg c j v) = leg c j ((K.obj j).ρ a v) :=
    ⟨(hc.desc
      { pt := c.pt
        ι := { app := fun j => ModuleCat.ofHom (leg c j ∘ₗ (K.obj j).ρ a)
               naturality := fun _ _ f => ModuleCat.hom_ext (LinearMap.ext fun v =>
                 (congrArg (leg c _) ((K.map f).2.apply a v)).symm.trans (leg_map c f _)) } }).hom,
      fun j v => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hc.fac _ j)) v⟩
  choose b hb using h
  exact ⟨AlgHom.ofLinearMap
    { toFun := b
      map_add' := fun a a' => linearMap_ext hc fun j v => by
        rw [LinearMap.add_apply, hb, hb, hb, map_add, LinearMap.add_apply, map_add]
      map_smul' := fun r a => linearMap_ext hc fun j v => by
        rw [RingHom.id_apply, LinearMap.smul_apply, hb, hb, map_smul, LinearMap.smul_apply,
          map_smul] }
    (linearMap_ext hc fun j v => by
      change b 1 (leg c j v) = leg c j v
      rw [hb, map_one, Module.End.one_apply])
    fun a a' => linearMap_ext hc fun j v => by
      change b (a * a') (leg c j v) = b a (b a' (leg c j v))
      rw [hb, hb, hb, map_mul, Module.End.mul_apply], hb⟩

/-- The colimit of the vector spaces of a diagram in `Rep(G)` underlies an object of `Rep(G)`, so
that the legs are morphisms. -/
theorem exists_colimitObj : ∃ (X : ClassicalRep G k) (e : c.pt ≃ₗ[k] X.V)
    (f : ∀ j, K.obj j ⟶ X), ∀ j v, (f j).1 v = e (leg c j v) := by
  obtain ⟨ρ, hρ⟩ := exists_colimitRep hc
  let X : ClassicalRep G k :=
    { V := c.pt
      ρ := ρ
      locallyFinite := fun v => by
        have hv : v ∈ ⨆ j, LinearMap.range (leg c j) := iSup_range_leg hc ▸ Submodule.mem_top
        induction hv using Submodule.iSup_induction' with
        | mem j _ hv =>
          obtain ⟨v, rfl⟩ := hv
          obtain ⟨N, hv, hN, hNρ⟩ := (K.obj j).locallyFinite v
          refine ⟨N.map (leg c j), Submodule.mem_map_of_mem hv, inferInstance, ?_⟩
          rintro a _ ⟨w, hw, rfl⟩
          exact ⟨_, hNρ a w hw, (hρ a j w).symm⟩
        | zero => exact ⟨⊥, zero_mem _, inferInstance, fun a w hw => by
            rw [(Submodule.mem_bot k).1 hw, map_zero]; exact zero_mem _⟩
        | add v w _ _ hv hw =>
          obtain ⟨N, hv, hN, hNρ⟩ := hv
          obtain ⟨M, hw, hM, hMρ⟩ := hw
          refine ⟨N ⊔ M, Submodule.add_mem_sup hv hw, inferInstance, fun a u hu => ?_⟩
          obtain ⟨n, hn, m, hm, rfl⟩ := Submodule.mem_sup.1 hu
          rw [map_add]
          exact Submodule.add_mem_sup (hNρ a n hn) (hMρ a m hm)
      iSup_weightSpace := by
        rw [← top_le_iff, ← iSup_range_leg hc, iSup_le_iff]
        rintro j
        rw [LinearMap.range_eq_map, ← (K.obj j).iSup_weightSpace, Submodule.map_iSup]
        refine iSup_mono fun x => Submodule.map_le_iff_le_comap.2 fun v hv =>
          mem_weightSpace.2 fun μ => ?_
        rw [hρ, mem_weightSpace.1 hv, map_smul] }
  exact ⟨X, LinearEquiv.refl k _, fun j => ⟨leg c j, fun a => LinearMap.ext fun v =>
    (hρ a j v).symm⟩, fun j v => rfl⟩

end Colimit

/-- The functor to vector spaces reflects colimits. -/
def isColimitOfForget (s : Cocone K) (hs : IsColimit (forget.mapCocone s)) : IsColimit s where
  desc t :=
    ⟨(hs.desc (forget.mapCocone t)).hom, fun a => linearMap_ext hs fun j v => by
      have h (w) : (hs.desc (forget.mapCocone t)).hom (leg (forget.mapCocone s) j w) =
          (t.ι.app j).1 w :=
        LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hs.fac (forget.mapCocone t) j)) w
      exact (congrArg _ ((s.ι.app j).2.apply a v).symm).trans ((h _).trans
        (((t.ι.app j).2.apply a v).trans (congrArg (t.pt.ρ a) (h v).symm)))⟩
  fac t j := hom_ext (ModuleCat.hom_ext_iff.1 (hs.fac (forget.mapCocone t) j))
  uniq t f hf := hom_ext (ModuleCat.hom_ext_iff.1
    (hs.uniq (forget.mapCocone t) (forget.map f) fun j => congrArg forget.map (hf j)))

/-- Every small diagram has a colimit, and its vector space is the colimit of the vector
spaces. -/
theorem exists_isColimit (K : J ⥤ ClassicalRep G k) :
    ∃ s : Cocone K, Nonempty (IsColimit s) ∧ Nonempty (IsColimit (forget.mapCocone s)) := by
  have hc := colimit.isColimit (K ⋙ forget)
  obtain ⟨X, e, f, hf⟩ := exists_colimitObj hc
  let s : Cocone K :=
    { pt := X
      ι := { app := f
             naturality := fun i j g => hom_ext (LinearMap.ext fun v => by
               refine (hf j _).trans (Eq.trans ?_ (hf i v).symm)
               rw [leg_map]) } }
  have hs : IsColimit (forget.mapCocone s) := hc.ofIsoColimit
    (Cocone.ext e.toModuleIso fun j => ModuleCat.hom_ext (LinearMap.ext fun v => (hf j v).symm))
  exact ⟨s, ⟨isColimitOfForget s hs⟩, ⟨hs⟩⟩

variable (G k) in
/-- `Rep(G)` has small colimits. -/
theorem hasColimits : HasColimitsOfSize.{u, u} (ClassicalRep G k) :=
  ⟨fun _ _ => ⟨fun K => by
    obtain ⟨s, ⟨hs⟩, -⟩ := exists_isColimit K
    exact ⟨⟨s, hs⟩⟩⟩⟩

variable (G k) in
/-- Colimits in `Rep(G)` are computed on the underlying vector spaces. -/
theorem preservesColimits_forget :
    PreservesColimitsOfSize.{u, u} (forget (G := G) (k := k)) :=
  ⟨fun {_ _} => ⟨fun {K} => by
    obtain ⟨s, ⟨hs⟩, ⟨hs'⟩⟩ := exists_isColimit K
    exact preservesColimit_of_preserves_colimit_cocone hs hs'⟩⟩

end QuantumGroup.ClassicalRep

end
