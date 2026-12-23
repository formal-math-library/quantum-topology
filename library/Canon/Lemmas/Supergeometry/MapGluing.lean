import Canon.Lemmas.Supergeometry.DomainMaps
import Canon.Supergeometry.EuclideanLine.Map

/-!
# Smooth maps from a glued supermanifold to a manifold

An even function is a morphism to the line, so that smooth maps to a manifold can be glued whenever
morphisms of supermanifolds can.

## Main results

* `Supermanifold.exists_mapToManifold`
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

namespace Supermanifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X]
  {A B M T T' : Supermanifold.{0}}

/-- An even function, as a morphism to the line. -/
def toReal (f : T.functions ⊤) (hf : (T.functions ⊤).parity f = f) : Hom T (superDomain 1 0 ⊤) :=
  toDomain (fun _ => f) Fin.elim0 (fun _ => hf) (fun j => j.elim0) fun x =>
    ⟨WithLp.toLp 2 fun _ => T.evalAt x f, trivial, fun _ => rfl⟩

theorem toReal_onGlobal (f : T.functions ⊤) (hf : (T.functions ⊤).parity f = f) :
    (toReal f hf).onGlobal (evenCoordinate 0) = f :=
  toDomain_evenCoordinate _ _ _ _ _ 0

theorem toReal_comp_eq {f : T.functions ⊤} {hf : (T.functions ⊤).parity f = f} {k : Hom T' T}
    {s : Hom T' (superDomain 1 0 ⊤)} :
    (toReal f hf).comp k = s ↔ k.onGlobal f = s.onGlobal (evenCoordinate 0) := by
  refine ⟨?_, fun h => hom_ext_coordinates (fun i => ?_) fun j => j.elim0⟩
  · rintro rfl
    rw [onGlobal_comp, toReal_onGlobal]
  · rw [Subsingleton.elim i 0, onGlobal_comp, toReal_onGlobal, h]

theorem toReal_comp {f : T.functions ⊤} {hf : (T.functions ⊤).parity f = f} {k : Hom T' T}
    {hk : (T'.functions ⊤).parity (k.onGlobal f) = k.onGlobal f} :
    (toReal f hf).comp k = toReal (k.onGlobal f) hk :=
  toReal_comp_eq.2 (toReal_onGlobal _ _).symm

/-- If the functions that define smooth maps on `A` and `B`, as morphisms to the line, come from
exactly one morphism on `M`, then so do the smooth maps. -/
theorem exists_mapToManifold {a : Hom A M} {b : Hom B M} (v : MapToManifold I X A)
    (w : MapToManifold I X B) (h : ∀ c, ∃! s : Hom M (superDomain 1 0 ⊤),
      s.comp a = toReal _ (v.parity_pullback c) ∧ s.comp b = toReal _ (w.parity_pullback c)) :
    ∃ u : MapToManifold I X M, u.comp a = v ∧ u.comp b = w := by
  choose s hs hu using h
  let P := a.onGlobal.toAlgHom.prod b.onGlobal.toAlgHom
  let V := v.pullback.prod w.pullback
  have hP (c) : P ((s c).onGlobal (evenCoordinate 0)) = V c := Prod.ext
    ((onGlobal_comp _ _ _).symm.trans ((hs c).1 ▸ toReal_onGlobal _ _))
    ((onGlobal_comp _ _ _).symm.trans ((hs c).2 ▸ toReal_onGlobal _ _))
  have hp (c) : (M.functions ⊤).parity ((s c).onGlobal (evenCoordinate 0)) =
      (s c).onGlobal (evenCoordinate 0) := by
    rw [← (s c).onGlobal.map_parity, parity_evenCoordinate]
  have key {c} {t : M.functions ⊤} (ht : (M.functions ⊤).parity t = t) (h : P t = V c) :
      (s c).onGlobal (evenCoordinate 0) = t := by
    rw [← hu c (toReal t ht) ⟨toReal_comp_eq.2 ((congrArg Prod.fst h).trans
      (toReal_onGlobal _ _).symm), toReal_comp_eq.2 ((congrArg Prod.snd h).trans
        (toReal_onGlobal _ _).symm)⟩, toReal_onGlobal]
  refine ⟨⟨{
    toFun := fun c => (s c).onGlobal (evenCoordinate 0)
    map_one' := key (map_one _) ((map_one P).trans (map_one V).symm)
    map_mul' := fun c c' => key (by rw [map_mul, hp, hp]) (by rw [map_mul, hP, hP, map_mul])
    map_zero' := key (map_zero _) ((map_zero P).trans (map_zero V).symm)
    map_add' := fun c c' => key (by rw [map_add, hp, hp]) (by rw [map_add, hP, hP, map_add])
    commutes' := fun r => key (AlgEquiv.commutes _ r) ((P.commutes r).trans (V.commutes r).symm) },
      hp⟩, ?_, ?_⟩
  exacts [MapToManifold.ext (AlgHom.ext fun c => congrArg Prod.fst (hP c)),
    MapToManifold.ext (AlgHom.ext fun c => congrArg Prod.snd (hP c))]

end Supermanifold

end
