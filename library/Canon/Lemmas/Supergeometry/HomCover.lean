import Canon.Lemmas.Supergeometry.Germs
import Canon.Lemmas.Supergeometry.Quotient
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Morphisms on the members of an open cover

## Main results

* `Supermanifold.existsUnique_hom_of_cover`: morphisms on open sets that cover a supermanifold,
  equal on the overlaps, come from exactly one morphism.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold

variable {M N : Supermanifold.{u}} {ι : Type u}

/-- Functions that are equal near every point are equal. -/
theorem eq_of_locally_eq {U : Opens M.space} {a b : M.functions U} (h : ∀ x ∈ U,
    ∃ (V : Opens M.space) (hV : V ≤ U), x ∈ V ∧ M.restrict hV a = M.restrict hV b) : a = b := by
  choose V hV hx e using h
  exact (existsUnique_glue (M := M) (W := fun x : U => V x.1 x.2) (fun _ => hV _ _)
    (fun x hxU => ⟨⟨x, hxU⟩, hx x hxU⟩) (fun x => M.restrict (hV x.1 x.2) a) fun _ _ =>
      (M.restrict_restrict _ _ _).trans (M.restrict_restrict _ _ _).symm).unique (fun _ => rfl)
        fun x => (e x.1 x.2).symm

theorem Hom.restrict_pullback_comp_inclusion {U V : Opens M.space} (h : U ≤ V) (f : Hom (M.sub V) N)
    (Q : Opens N.space) (a : N.functions Q) {R : Opens M.space}
    (hR : R ≤ subImage (Opens.comap (f.comp (M.inclusion h)).toContinuousMap Q))
    (hR' : R ≤ subImage (Opens.comap f.toContinuousMap Q)) :
    M.restrict hR ((f.comp (M.inclusion h)).pullback Q a) = M.restrict hR' (f.pullback Q a) :=
  (M.restrict_restrict _ _ _).trans (M.restrict_restrict _ _ _)

theorem Hom.restrict_pullback_eq {U U' : Opens M.space} {f : Hom (M.sub U) N}
    {f' : Hom (M.sub U') N} (h : f.comp (M.inclusion (inf_le_left : U ⊓ U' ≤ U)) =
      f'.comp (M.inclusion inf_le_right)) {V : Opens N.space} (a : N.functions V)
    {R : Opens M.space} (hR : R ≤ subImage (Opens.comap f.toContinuousMap V))
    (hR' : R ≤ subImage (Opens.comap f'.toContinuousMap V)) :
    M.restrict hR (f.pullback V a) = M.restrict hR' (f'.pullback V a) := by
  have hR₁ : R ≤ subImage (Opens.comap (f.comp
      (M.inclusion (inf_le_left : U ⊓ U' ≤ U))).toContinuousMap V) := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := hR hx
    obtain ⟨z, -, e⟩ := hR' hx
    exact ⟨⟨y.1, y.2, e ▸ z.2⟩, hy, rfl⟩
  rw [← f.restrict_pullback_comp_inclusion inf_le_left V a hR₁ hR]
  have key : ∀ k : Hom (M.sub (U ⊓ U')) N, k = f'.comp (M.inclusion inf_le_right) →
      ∀ hk : R ≤ subImage (Opens.comap k.toContinuousMap V),
        M.restrict hk (k.pullback V a) = M.restrict hR' (f'.pullback V a) := by
    rintro _ rfl hk
    exact f'.restrict_pullback_comp_inclusion inf_le_right V a hk hR'
  exact key _ h hR₁

/-- Morphisms on the members of an open cover, equal on the overlaps, come from exactly one
morphism. -/
theorem existsUnique_hom_of_cover {O : ι → Opens M.space} (hO : ∀ x, ∃ i, x ∈ O i)
    (f : ∀ i, Hom (M.sub (O i)) N)
    (hf : ∀ i j, (f i).comp (M.inclusion (inf_le_left : O i ⊓ O j ≤ O i)) =
      (f j).comp (M.inclusion inf_le_right)) :
    ∃! g : Hom M N, ∀ i, g.comp (M.incl (O i)) = f i := by
  let c : C(M.space, N.space) := ContinuousMap.liftCover (fun i => (O i : Set M.space))
    (fun i => (f i).toContinuousMap) (fun i j x hi hj =>
      congrArg (fun k : Hom (M.sub (O i ⊓ O j)) N => k ⟨x, hi, hj⟩) (hf i j))
    fun x => (hO x).imp fun i hi => (O i).2.mem_nhds hi
  have hc (i) (x : O i) : c x.1 = f i x :=
    ContinuousMap.liftCover_coe (S := fun i => (O i : Set M.space)) x
  let W (V : Opens N.space) (i) : Opens M.space := subImage (Opens.comap (f i).toContinuousMap V)
  have hW (V i) : W V i ≤ Opens.comap c V := by
    rintro _ ⟨x, hx, rfl⟩
    exact (congrArg (· ∈ V) (hc i x)).mpr hx
  have hV (V) : ∀ x ∈ Opens.comap c V, ∃ i, x ∈ W V i := fun x hx => by
    obtain ⟨i, hi⟩ := hO x
    exact ⟨i, ⟨x, hi⟩, (congrArg (· ∈ V) (hc i ⟨x, hi⟩)).mp hx, rfl⟩
  have key (V) (b : N.functions V) := existsUnique_glue (hW V) (hV V)
    (fun i => (f i).pullback V b) fun i j => Hom.restrict_pullback_eq (hf i j) b _ _
  choose F hF hu using key
  let r (V i) : SuperCommAlgebra.Hom (M.functions (Opens.comap c V)) (M.functions (W V i)) :=
    M.restrict (hW V i)
  let p (V i) : SuperCommAlgebra.Hom (N.functions V) (M.functions (W V i)) := (f i).pullback V
  have h (V a i) : r V i (F V a) = p V i a := hF V a i
  have hu (V a b) (e : ∀ i, r V i b = p V i a) : F V a = b := (hu V a b e).symm
  let P (V) : SuperCommAlgebra.Hom (N.functions V) (M.functions (Opens.comap c V)) :=
    { toFun := F V
      map_one' := hu V _ _ fun i => (map_one (r V i).toAlgHom).trans
        (map_one (p V i).toAlgHom).symm
      map_mul' := fun a b => hu V _ _ fun i => (map_mul (r V i).toAlgHom _ _).trans
        ((congrArg₂ (· * ·) (h V a i) (h V b i)).trans (map_mul (p V i).toAlgHom _ _).symm)
      map_zero' := hu V _ _ fun i => (map_zero (r V i).toAlgHom).trans
        (map_zero (p V i).toAlgHom).symm
      map_add' := fun a b => hu V _ _ fun i => (map_add (r V i).toAlgHom _ _).trans
        ((congrArg₂ (· + ·) (h V a i) (h V b i)).trans (map_add (p V i).toAlgHom _ _).symm)
      commutes' := fun x => hu V _ _ fun i => ((r V i).toAlgHom.commutes x).trans
        ((p V i).toAlgHom.commutes x).symm
      map_parity := fun a => hu V _ _ fun i => ((r V i).map_parity _).trans
        ((congrArg (M.functions (W V i)).parity (h V a i)).trans ((p V i).map_parity a).symm) }
  let g : Hom M N :=
    { toContinuousMap := c
      pullback := P
      pullback_restrict := fun {V V'} hV a => hu V _ _ fun i => by
        have hm : W V i ≤ W V' i := subImage_mono fun x hx => hV hx
        refine (M.restrict_restrict _ _ _).trans (Eq.trans ?_ ((f i).pullback_restrict hV a).symm)
        exact (M.restrict_restrict hm (hW V' i) _).symm.trans
          (congrArg (M.restrict hm) (h V' a i)) }
  refine ⟨g, fun i => Hom.ext_of_pullback (ContinuousMap.ext (hc i)) fun V a => ?_,
    fun g' hg' => ?_⟩
  · refine Eq.trans ?_ (congrArg (M.restrict (subImage_mono fun x hx =>
      (congrArg (· ∈ V) (hc i x)).mp hx)) (h V a i))
    exact (M.restrict_restrict _ _ _).symm
  · have e : g'.toContinuousMap = c := ContinuousMap.ext fun x => by
      obtain ⟨i, hi⟩ := hO x
      exact (congrArg (fun k : Hom (M.sub (O i)) N => k ⟨x, hi⟩) (hg' i)).trans (hc i ⟨x, hi⟩).symm
    refine Hom.ext_of_pullback e fun V a => ?_
    have hle : Opens.comap c V ≤ Opens.comap g'.toContinuousMap V := e ▸ le_rfl
    have key (i) : ∀ k : Hom (M.sub (O i)) N, g'.comp (M.incl (O i)) = k →
        ∀ hk : subImage (Opens.comap k.toContinuousMap V) ≤ Opens.comap g'.toContinuousMap V,
          M.restrict hk (g'.pullback V a) = k.pullback V a := by
      rintro _ rfl hk
      rfl
    have hF : F V a = M.restrict hle (g'.pullback V a) := hu V _ _ fun i =>
      (M.restrict_restrict _ _ _).trans (key i _ (hg' i) _)
    exact (M.restrict_refl _ _).symm.trans
      ((M.restrict_restrict _ hle _).symm.trans (congrArg (M.restrict (e ▸ le_rfl)) hF.symm))

end Supermanifold

end
