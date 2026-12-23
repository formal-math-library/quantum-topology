import Mathlib.Topology.Sheaves.Flasque

/-!
# Flasque is a local property

A sheaf of abelian groups whose restriction maps are surjective between the opens inside each
member of an open cover is flasque.

## Main results

* `TopCat.Sheaf.isFlasque_of_locally`
-/

universe u

open CategoryTheory TopologicalSpace Opposite

namespace TopCat.Sheaf

variable {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X)

/-- A sheaf that is flasque below the opens of a cover is flasque. -/
theorem isFlasque_of_locally
    (h : ∀ x : X, ∃ W : Opens X, x ∈ W ∧ ∀ ⦃U V : Opens X⦄ (hVU : V ≤ U), U ≤ W →
      Function.Surjective (F.obj.map (homOfLE hVU).op)) :
    F.IsFlasque := by
  refine ⟨fun {U₁ V₁} i => (AddCommGrpCat.epi_iff_surjective _).2 fun s => ?_⟩
  obtain ⟨U⟩ := U₁
  obtain ⟨V⟩ := V₁
  have hVU : V ≤ U := i.unop.le
  rw [show i = (homOfLE hVU).op from Quiver.Hom.unop_inj (Subsingleton.elim _ _)]
  let res {A B : Opens X} (hAB : B ≤ A) (t : F.obj.obj (op A)) : F.obj.obj (op B) :=
    F.obj.map (homOfLE hAB).op t
  have res_res {A B C : Opens X} (hAB : B ≤ A) (hBC : C ≤ B) (t : F.obj.obj (op A)) :
      res hBC (res hAB t) = res (hBC.trans hAB) t :=
    (Functor.map_comp_apply F.obj (homOfLE hAB).op (homOfLE hBC).op t).symm
  let Ext := Σ' (p : Σ A : Opens X, F.obj.obj (op A)), ∃ (h₁ : V ≤ p.1) (_ : p.1 ≤ U),
    res h₁ p.2 = s
  let r : Ext → Ext → Prop := fun p q => ∃ hpq : p.1.1 ≤ q.1.1, res hpq q.1.2 = p.1.2
  obtain ⟨⟨⟨A, t⟩, hVA, hAU, ht⟩, hmax⟩ := exists_maximal_of_chains_bounded (r := r)
    (fun c hc => by
      rcases c.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
      · exact ⟨⟨⟨V, s⟩, le_rfl, hVU, ConcreteCategory.congr_hom (F.obj.map_id (op V)) s⟩, fun _ hp => hp.elim⟩
      let f : c → Opens X := fun p => p.1.1.1
      obtain ⟨g, hg, -⟩ : ∃! g, Presheaf.IsGluing F.obj f (fun p => p.1.1.2) g := by
        refine F.existsUnique_gluing _ _ fun p q => ?_
        have comparable : ∀ {p q : c}, r p.1 q.1 →
            res (inf_le_left : f p ⊓ f q ≤ f p) p.1.1.2 = res inf_le_right q.1.1.2 := by
          intro p q ⟨hpq, e⟩
          rw [← e, res_res]
        rcases eq_or_ne p.1 q.1 with e | e
        · obtain rfl : p = q := Subtype.ext e
          rfl
        rcases hc p.2 q.2 e with h' | h'
        · exact comparable h'
        · obtain ⟨hqp, e'⟩ := h'
          change res (inf_le_left : f p ⊓ f q ≤ f p) p.1.1.2 = res inf_le_right q.1.1.2
          rw [← e', res_res]
      have hle : ∀ p : c, p.1.1.1 ≤ iSup f := fun p => le_iSup f p
      refine ⟨⟨⟨iSup f, g⟩, p₀.2.1.trans (hle ⟨p₀, hp₀⟩), iSup_le fun p => p.1.2.2.1, ?_⟩,
        fun p hp => ⟨hle ⟨p, hp⟩, hg ⟨p, hp⟩⟩⟩
      rw [← res_res (hle ⟨p₀, hp₀⟩) p₀.2.1]
      exact (congrArg (res p₀.2.1) (hg ⟨p₀, hp₀⟩)).trans p₀.2.2.2)
    (fun {p q w} ⟨h₁, e₁⟩ ⟨h₂, e₂⟩ => ⟨h₁.trans h₂, by rw [← res_res h₂ h₁, e₂, e₁]⟩)
  have hUA : U ≤ A := by
    intro x hx
    obtain ⟨W, hxW, hW⟩ := h x
    obtain ⟨t', ht'⟩ := hW (inf_le_right : A ⊓ (U ⊓ W) ≤ U ⊓ W) inf_le_right
      (res inf_le_left t)
    let f : Fin 2 → Opens X := ![A, U ⊓ W]
    let sf : (i : Fin 2) → F.obj.obj (op (f i))
      | 0 => t
      | 1 => t'
    obtain ⟨g, hg, -⟩ : ∃! g, Presheaf.IsGluing F.obj f sf g := by
      refine F.existsUnique_gluing _ _ ?_
      simp only [Presheaf.IsCompatible, Fin.forall_fin_two]
      refine ⟨⟨rfl, ht'.symm⟩, ?_, rfl⟩
      have hswap : (U ⊓ W) ⊓ A ≤ A ⊓ (U ⊓ W) := le_of_eq (inf_comm _ _)
      change res (inf_le_left : (U ⊓ W) ⊓ A ≤ U ⊓ W) t' = res inf_le_right t
      rw [← res_res (inf_le_right : A ⊓ (U ⊓ W) ≤ U ⊓ W) hswap]
      exact (congrArg (res hswap) ht').trans (res_res _ _ _)
    have hle : iSup f ≤ U := iSup_le (Fin.forall_fin_two.2 ⟨hAU, inf_le_left⟩)
    have hA : A ≤ iSup f := le_iSup f 0
    obtain ⟨h', -⟩ := hmax ⟨⟨iSup f, g⟩, hVA.trans hA, hle,
      (res_res hA hVA g).symm.trans ((congrArg (res hVA) (hg 0)).trans ht)⟩ ⟨hA, hg 0⟩
    exact h' ((le_iSup f 1) ⟨hx, hxW⟩)
  exact ⟨res hUA t, (res_res hUA hVU t).trans ht⟩

end TopCat.Sheaf
