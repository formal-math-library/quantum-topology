/-
Convolution commutes with turning the torus round.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Convolution
import Canon.Lemmas.Algebra.Homology.AlternatingCech.Square
import Canon.Lemmas.StatementNotions.EquivariantSheaf.Inversion.ExternalProduct
import Canon.Lemmas.StatementNotions.EquivariantSheaf.Inversion.Pullback

/-!
# Convolution and turning the torus round

Derived tensor products, pushforwards along projections and convolutions of transported complexes
are the transports of those of the complexes.

## Main results

* `StatementNotions.EquivariantSheaf.Inversion.nonempty_derivedTensor_transport`
* `StatementNotions.EquivariantSheaf.Inversion.derivedPushforwardSndIso`
* `StatementNotions.EquivariantSheaf.Inversion.nonempty_convolution_transport`
-/

open CategoryTheory CategoryTheory.Linear CategoryTheory.Limits TensorProduct AlgebraicGeometry
  GradedRingDiagram

noncomputable section

namespace StatementNotions.EquivariantSheaf.Inversion

variable {P Q R : Type} [Preorder P] [Preorder Q] [Preorder R] {X X' : GradedRingDiagram P}
  {Y Y' : GradedRingDiagram Q} {Z Z' : GradedRingDiagram R} (e : Inversion X' X)
  (f : Inversion Y' Y) (g : Inversion Z' Z)

/-- **Derived tensor products commute with turning the torus round.** -/
theorem nonempty_derivedTensor_transport (A B : DerivedCategory X.Modules) :
    Nonempty (((derivedTensor X').obj (e.transport.obj A)).obj (e.transport.obj B) ≅
      e.transport.obj (((derivedTensor X).obj A).obj B)) := by
  obtain ⟨i⟩ := e.nonempty_derivedExternalProduct_transport e A B
  obtain ⟨j⟩ := e.nonempty_derivedPullback_transport (e.prod e) (Map.diagonal X)
    (((derivedExternalProduct X X).obj A).obj B)
  rw [e.conj_diagonal] at j
  exact ⟨(derivedPullback (Map.diagonal X')).mapIso i ≪≫ j⟩

section Pushforward

variable {ι : Type} (pos : Finset ι → P)
  (hpos : ∀ {S T : Finset ι}, S.Nonempty → S ⊆ T → pos S ≤ pos T)

theorem site_map_siteHom {U U' : P} (h : U ≤ U') {A B : Y'.Site} (a : A ⟶ B) :
    (e.prod f).site.map (siteHom (X := X') h a) = siteHom (X := X) h (f.site.map a) :=
  Subtype.ext (congrArg (· ⊗ₜ[ℂ] f.app B.pos a.1) (map_one (e.app U')))

/-- The values of the systems of a transported module. -/
def sndObjIso (M : (X.prod Y).Modules) (S : Finset ι) :
    sndObj pos ((e.prod f).restriction.obj M) S ≅ f.restriction.obj (sndObj pos M S) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun _ => Iso.refl _) fun {A B} a => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun hS => ?_)
    exact congrArg (fun g => M.obj.map g (x hS)) (e.site_map_siteHom f le_rfl a))

/-- The systems of transported modules. -/
def sndSystemIso :
    (e.prod f).restriction ⋙ sndSystem (X := X') (Y := Y') pos hpos ≅
      sndSystem (X := X) (Y := Y) pos hpos ⋙
        (Functor.whiskeringRight _ _ _).obj f.restriction :=
  NatIso.ofComponents
    (fun M => NatIso.ofComponents (fun S => e.sndObjIso f pos M S) fun {S T} h => by
      refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun A => ModuleCat.hom_ext
        (LinearMap.ext fun x => ?_)))
      refine funext fun hT => ?_
      by_cases hS : S.Nonempty
      · refine (sndTrans_apply pos hpos ((e.prod f).restriction.obj M) (leOfHom h) hS hT.down
          A x).trans ?_
        refine Eq.trans ?_ (sndTrans_apply pos hpos M (leOfHom h) hS hT.down
          (f.site.obj A) x).symm
        refine congrArg (fun g => M.obj.map g
          (sndAt (M := (e.prod f).restriction.obj M) (pos := pos) x hS)) ?_
        rw [← CategoryTheory.Functor.map_id f.site]
        exact e.site_map_siteHom f _ _
      · exact (sndTrans_apply_of_empty pos hpos ((e.prod f).restriction.obj M) (leOfHom h)
          hS hT.down A x).trans (sndTrans_apply_of_empty pos hpos M (leOfHom h) hS hT.down
            (f.site.obj A) x).symm)
    fun {M N} α => NatTrans.ext <| funext fun S => ObjectProperty.hom_ext _ <| NatTrans.ext <|
      funext fun A => ModuleCat.hom_ext <| LinearMap.ext fun x => rfl

end Pushforward

section Čech

variable {ι : Type} {W W' : GradedRingDiagram {s : Finset ι // s.Nonempty}} (θ : Inversion W' W)

theorem conj_proj₁₂ :
    (θ.prod (e.prod g)).conj (e.prod θ) (Map.proj₁₂ X W Z) = Map.proj₁₂ X' W' Z' := by
  rw [Map.proj₁₂, conj_lift, conj_comp _ (e.prod g), conj_snd, conj_fst, conj_fst]
  rfl

theorem conj_proj₂₃ :
    (θ.prod (e.prod g)).conj (θ.prod g) (Map.proj₂₃ X W Z) = Map.proj₂₃ X' W' Z' := by
  rw [Map.proj₂₃, conj_lift, conj_comp _ (e.prod g), conj_snd, conj_snd, conj_fst]
  rfl

variable [LinearOrder ι] [Fintype ι] [Nonempty ι]

/-- **Pushforwards along projections commute with turning the torus round.** -/
def derivedPushforwardSndIso :
    (θ.prod f).transport ⋙ derivedPushforwardSnd W' Y' ≅
      derivedPushforwardSnd W Y ⋙ f.transport :=
  AlternatingCech.descendTotalOnSquareIso (AlternatingCech.isUpperFamily_nonemptyFamily ι)
    (θ.sndSystemIso f chartPos fun hS h => chartPos_mono hS h)

/-- **Convolution commutes with turning the torus round.** -/
theorem nonempty_convolution_transport (B : DerivedCategory (W.prod Z).Modules)
    (A : DerivedCategory (X.prod W).Modules) :
    Nonempty (((convolution X' W' Z').obj ((θ.prod g).transport.obj B)).obj
        ((e.prod θ).transport.obj A) ≅
      (e.prod g).transport.obj (((convolution X W Z).obj B).obj A)) := by
  let h₃ := θ.prod (e.prod g)
  obtain ⟨e₁⟩ := h₃.nonempty_derivedPullback_transport (e.prod θ) (Map.proj₁₂ X W Z) A
  obtain ⟨e₂⟩ := h₃.nonempty_derivedPullback_transport (θ.prod g) (Map.proj₂₃ X W Z) B
  rw [e.conj_proj₁₂ g θ] at e₁
  rw [e.conj_proj₂₃ g θ] at e₂
  obtain ⟨e₃⟩ := h₃.nonempty_derivedTensor_transport
    ((derivedPullback (Map.proj₁₂ X W Z)).obj A) ((derivedPullback (Map.proj₂₃ X W Z)).obj B)
  exact ⟨(derivedPushforwardSnd W' (X'.prod Z')).mapIso
    (((derivedTensor (W'.prod (X'.prod Z'))).mapIso e₁).app _ ≪≫
      ((derivedTensor (W'.prod (X'.prod Z'))).obj _).mapIso e₂ ≪≫ e₃) ≪≫
    ((e.prod g).derivedPushforwardSndIso θ).app _⟩

end Čech

end StatementNotions.EquivariantSheaf.Inversion

end
