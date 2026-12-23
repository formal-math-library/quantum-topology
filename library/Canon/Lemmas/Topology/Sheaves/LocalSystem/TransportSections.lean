import Canon.Lemmas.Topology.Sheaves.LocalSystem.GermFamily
import Canon.Lemmas.Topology.Sheaves.LocalSystem.Transport
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Sections of a locally constant sheaf over a path-connected open set

A section of a sheaf with a parallel transport over a path-connected open set is determined by its
germ at one point. If the sheaf is locally constant and the space locally path-connected, the germs
of sections are those that are fixed by the transport along the loops inside the open set.

## Main results

* `TopCat.Sheaf.Transport.germ_injective`: sections are determined by one germ.
* `TopCat.Sheaf.Transport.exists_germ_eq`: the germs of sections.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Topology

noncomputable section

namespace TopCat.Sheaf

variable {K : Type u} [CommRing K] {X : TopCat.{u}} {F : X.Sheaf (ModuleCat.{u} K)}

/-- **Over a path-connected open set sections are determined by one germ.** -/
theorem Transport.germ_injective (T : F.Transport) {W : Opens X} (hW : IsPathConnected (W : Set X))
    {w : X} (hw : w ∈ W) : Function.Injective (F.presheaf.germ W w hw) := fun s s' h ↦
  Presheaf.section_ext F _ _ _ fun y hy ↦ by
    obtain ⟨γ, hγ⟩ := hW.joinedIn w hw y hy
    exact (T.map_germ W s hw hy γ hγ).symm.trans
      ((congrArg _ h).trans (T.map_germ W s' hw hy γ hγ))

/-- **Over a path-connected open set the germs of sections are those fixed by the loops.** -/
theorem Transport.exists_germ_eq [LocallyPathConnectedSpace X] (T : F.Transport)
    (hF : F.IsLocallyConstant) {W : Opens X} (hW : IsPathConnected (W : Set X)) {w : X}
    (hw : w ∈ W) {a : F.presheaf.stalk w}
    (ha : ∀ γ : Path w w, (∀ t, γ t ∈ W) → T.map (.mk γ) a = a) :
    ∃! s : F.presheaf.obj (op W), (F.presheaf.germ W w hw).hom s = a := by
  have htr : ∀ {x y z : X} {p : Path x y} {q : Path y z}, (∀ t, p t ∈ W) → (∀ t, q t ∈ W) →
      ∀ t, (p.trans q) t ∈ W := fun {x y z p q} hp hq t ↦ by
    have ht := (Path.trans_range p q).le (Set.mem_range_self t)
    obtain ⟨r, hr⟩ | ⟨r, hr⟩ := ht
    exacts [hr ▸ hp r, hr ▸ hq r]
  have hj : ∀ y ∈ W, ∃ γ : Path w y, ∀ t, γ t ∈ W := fun y hy ↦ hW.joinedIn w hw y hy
  choose γ hγ using hj
  -- the transported germ does not depend on the path in `W`
  have key : ∀ y (hy : y ∈ W) (β : Path w y), (∀ t, β t ∈ W) →
      T.map (.mk β) a = T.map (.mk (γ y hy)) a := fun y hy β hβ ↦ by
    have e := ha (β.trans (γ y hy).symm) (htr hβ fun t ↦ hγ y hy _)
    conv_rhs => rw [← e]
    rw [← LinearMap.comp_apply, ← T.map_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
  obtain ⟨s, hs, -⟩ := F.existsUnique_section_of_germs (U := W)
    (fun y hy ↦ T.map (.mk (γ y hy)) a) fun y hy ↦ by
      obtain ⟨V, hyV, hV⟩ := hF y
      obtain ⟨φ⟩ := nonempty_frame_of_isConstant F V hV
      obtain ⟨N, ⟨hN, hyN, hNc⟩, hNW⟩ := (isOpen_isPathConnected_basis y).mem_iff.1
        ((W ⊓ V).isOpen.mem_nhds ⟨hy, hyV⟩)
      obtain ⟨b, hb⟩ := (φ.equiv y hyV).surjective (T.map (.mk (γ y hy)) a)
      let N' : Opens X := ⟨N, hN⟩
      have hNW' : N' ≤ W := fun z hz ↦ (hNW hz).1
      have hNV : N' ≤ V := fun z hz ↦ (hNW hz).2
      refine ⟨N', hNW', F.presheaf.map (homOfLE hNV).op (φ.sec b), hyN, fun z hz ↦ ?_⟩
      obtain ⟨β, hβ⟩ := hNc.joinedIn y hyN z hz
      rw [F.presheaf.germ_res_apply, ← key z (hNW' hz) ((γ y hy).trans β)
        (htr (hγ y hy) fun t ↦ hNW' (hβ t)), Path.Homotopic.Quotient.mk_trans, T.map_trans,
        LinearMap.comp_apply, ← hb]
      exact (T.map_germ V (φ.sec b) hyV (hNV hz) β fun t ↦ hNV (hβ t)).symm
  have h : (F.presheaf.germ W w hw).hom s = a := (hs w hw).trans (ha _ (hγ w hw))
  exact ⟨s, h, fun s' hs' ↦ T.germ_injective hW hw (hs'.trans h.symm)⟩

end TopCat.Sheaf
