import Canon.Other.Proofs.Lemmas.FactorizationHomology.PunctureKernel.Lasso

/-!
# The kernel of filling in a point

Isotopies of families of discs off the centre of a disc which become homotopic in the filled
surface differ by conjugates of loops of one disc round the puncture. So a functor which kills
these loops takes the same values on them.

## Main results

* `Canon.map_eq_of_homotopic_includeOpen`
-/

open CategoryTheory Topology

noncomputable section

namespace Canon

universe v w u

open FibreDescent PunctureKernel

variable {S : Type u} [TopologicalSpace S] [T2Space S] {o : SurfaceOrientation S}

/-- A functor which kills the renumbered puncture loops identifies isotopies off the point which
are homotopic in the filled surface. -/
theorem map_eq_of_homotopic_includeOpen (d : DiscEmbeddings o 1) {r : ℕ}
    {C : Type w} [Category.{v} C]
    (F : FundamentalGroupoid
      (DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) (r + 1))
        ⥤ C)
    (hloop : ∀ (τ : Equiv.Perm (Fin (r + 1)))
      (e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r),
      F.map (X := ⟨(DiscConfiguration.relabel τ).precomp (d.punctureInterval.join r e)⟩)
        (Y := ⟨(DiscConfiguration.relabel τ).precomp (d.punctureInterval.join r e)⟩)
        (Path.Homotopic.Quotient.mk ((d.punctureLoop e).map
          (DiscConfiguration.relabel τ).precomp.continuous)) = 𝟙 _)
    {e e' : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl)
      (r + 1)}
    (p q : Path e e')
    (hpq : (p.map (DiscEmbeddings.includeOpen (o := o)
      (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl (r := r + 1)).continuous).Homotopic
      (q.map (DiscEmbeddings.includeOpen (o := o)
        (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl (r := r + 1)).continuous)) :
    F.map (X := ⟨e⟩) (Y := ⟨e'⟩) (Path.Homotopic.Quotient.mk p) =
      F.map (Path.Homotopic.Quotient.mk q) := by
  refine map_eq_of_killsFibreLoops F (killsFibreLoops_pairs _ ?_) p q hpq
  intro f i c δ ρ hδ hρ hsmall hin hout b l hl
  exact IsLasso.pathImage_lasso ⟨hδ, hρ, hsmall, hin, hout⟩ F (fun τ e => hloop τ e) l hl

end Canon

end
