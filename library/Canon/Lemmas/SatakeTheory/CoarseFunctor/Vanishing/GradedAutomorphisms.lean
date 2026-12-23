import Canon.Lemmas.CategoryTheory.UniversalArrowSquare

/-!
# Universal arrows and automorphisms that depend on the degree

Let `F` take universal arrows to a functor `Q` to universal arrows to `G`, up to an isomorphism
`Q ⋙ F ≅ L ⋙ G`.  The isomorphism may be changed by every automorphism of `Q ⋙ F`, if the source of
`Q` is detected by some objects on whose images each automorphism extends to one of `F`.

## Main results

* `SatakeTheory.CoarseFunctor.isUniversalArrowTo_of_automorphism`: the change of the isomorphism.
* `SatakeTheory.CoarseFunctor.isUniversalArrowTo_map_comp`: functors that commute with exterior
  products keep universal arrows.
-/

open CategoryTheory

namespace SatakeTheory.CoarseFunctor

variable {V T D E : Type*} [Category* V] [Category* T] [Category* D] [Category* E] {Q : V ⥤ T}
  {F : T ⥤ E} {L : V ⥤ D} {G : D ⥤ E} (ν : Q ⋙ F ≅ L ⋙ G) [Q.IsRightAdjoint] [L.IsLeftAdjoint]
  (hF : ∀ {N : T} {H : V} {h : N ⟶ Q.obj H}, Q.IsUniversalArrowTo h →
    G.IsUniversalArrowTo (F.map h ≫ ν.hom.app H))

include hF

/-- Maps to the image of the right adjoint of `L`. -/
private theorem bijective_map_comp (Y : D) (N : T) : Function.Bijective
    fun f : N ⟶ Q.obj (L.rightAdjoint.obj Y) => F.map f ≫ ν.hom.app (L.rightAdjoint.obj Y) ≫
      G.map ((Adjunction.ofIsLeftAdjoint L).counit.app Y) := by
  let adj := Adjunction.ofIsLeftAdjoint L
  let adj' := Adjunction.ofIsRightAdjoint Q
  have h1 := adj'.isUniversalArrowTo_unit N
  refine (Function.Bijective.of_comp_iff _ (h1 (L.rightAdjoint.obj Y))).1 ?_
  have h2 := (hF h1 Y).comp (adj.homEquiv (Q.leftAdjoint.obj N) Y).symm.bijective
  refine (congrArg Function.Bijective (funext fun t => ?_)).mp h2
  have h3 := ν.hom.naturality t
  dsimp at h3
  simp [adj.homEquiv_counit, reassoc_of% h3, adj]

variable {ι : Type*} {S : ι → V}
  (hS : ∀ (i : ι) (w : F.obj (Q.obj (S i)) ≅ F.obj (Q.obj (S i))), ∃ ω : F ≅ F,
    ω.hom.app (Q.obj (S i)) = w.hom)
  (hQ : ∀ {c : V} (z : Q.obj c ⟶ Q.obj c), (∀ i, ∃ a : Q.obj c ≅ Q.obj c, ∀ τ : S i ⟶ c,
    Q.map τ ≫ z = Q.map τ ≫ a.hom) → IsIso z)
  {N : T} {H : V} {h : N ⟶ Q.obj H} (hh : Q.IsUniversalArrowTo h)

include hS hQ hh

/-- **Universal arrows may be changed by automorphisms** of the image of `Q`. -/
theorem isUniversalArrowTo_of_automorphism (W : Q ⋙ F ≅ Q ⋙ F) :
    G.IsUniversalArrowTo (F.map h ≫ W.hom.app H ≫ ν.hom.app H) := by
  intro Y
  let adj := Adjunction.ofIsLeftAdjoint L
  let c := L.rightAdjoint.obj Y
  let e : F.obj (Q.obj c) ⟶ G.obj Y := ν.hom.app c ≫ G.map (adj.counit.app Y)
  have h1 (N : T) : Function.Bijective fun f : N ⟶ Q.obj c => F.map f ≫ e :=
    bijective_map_comp ν hF Y N
  have h2 {H' : V} (t : H' ⟶ c) :
      F.map (Q.map t) ≫ W.hom.app c = W.hom.app H' ≫ F.map (Q.map t) := W.hom.naturality t
  obtain ⟨z, hz⟩ := (h1 _).2 (W.hom.app c ≫ e)
  have hz' : F.map z ≫ e = W.hom.app c ≫ e := hz
  have h3 (ω : F ≅ F) : ∃ a : Q.obj c ≅ Q.obj c, F.map a.hom ≫ e = ω.hom.app (Q.obj c) ≫ e := by
    obtain ⟨a, ha⟩ := (h1 _).2 (ω.hom.app (Q.obj c) ≫ e)
    obtain ⟨b, hb⟩ := (h1 _).2 (ω.inv.app (Q.obj c) ≫ e)
    have ha' : F.map a ≫ e = ω.hom.app (Q.obj c) ≫ e := ha
    have hb' : F.map b ≫ e = ω.inv.app (Q.obj c) ≫ e := hb
    exact ⟨⟨a, b, (h1 _).1 (by simp [hb', ha']), (h1 _).1 (by simp [hb', ha'])⟩, ha⟩
  have h4 : IsIso z := hQ z fun i => by
    obtain ⟨ω, hω⟩ := hS i (W.app (S i))
    obtain ⟨a, ha⟩ := h3 ω
    refine ⟨a, fun τ => (h1 _).1 ?_⟩
    simp [hz', ha, reassoc_of% (h2 τ), hω]
  refine (Function.Bijective.of_comp_iff _ (adj.homEquiv H Y).symm.bijective).1 ?_
  have h5 := (h1 N).comp (((asIso z).homToEquiv (Z := N)).bijective.comp (hh c))
  refine (congrArg Function.Bijective (funext fun t => ?_)).mp h5
  have h6 : F.map (Q.map t) ≫ ν.hom.app c = ν.hom.app H ≫ G.map (L.map t) := ν.hom.naturality t
  simp [adj.homEquiv_counit, hz', reassoc_of% (h2 t), reassoc_of% h6, e]

/-- **Functors that commute with exterior products keep universal arrows.** -/
theorem isUniversalArrowTo_map_comp {B C : Type*} [Category* B] [Category* C] {A : C ⥤ E}
    {p : B ⥤ C} {b : B ⥤ D} (α : p ⋙ A ≅ b ⋙ G) {F₀ : T ⥤ C} {L₀ : V ⥤ B}
    (ν₀ : Q ⋙ F₀ ≅ L₀ ⋙ p) (u : F₀ ⋙ A ≅ F) (g : L₀ ⋙ b ≅ L) :
    G.IsUniversalArrowTo (A.map (F₀.map h ≫ ν₀.hom.app H) ≫ α.hom.app (L₀.obj H)) := by
  let W : Q ⋙ F ≅ Q ⋙ F := Functor.isoWhiskerLeft Q u.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ν₀ A ≪≫ Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft L₀ α ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight g G ≪≫ ν.symm
  refine (Functor.IsUniversalArrowTo.postcomp_iff (g.hom.app H) _).1
    ((Functor.IsUniversalArrowTo.precomp_iff (u.inv.app N) _).1 ?_)
  refine (congrArg G.IsUniversalArrowTo ?_).mp
    (isUniversalArrowTo_of_automorphism ν hF hS hQ hh W)
  have h1 : F.map h ≫ u.inv.app (Q.obj H) = u.inv.app N ≫ A.map (F₀.map h) := u.inv.naturality h
  simp [W, reassoc_of% h1]

end SatakeTheory.CoarseFunctor
