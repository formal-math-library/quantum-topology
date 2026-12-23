import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Extension.Compare
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Extension.Comparison

/-!
# Cocones extended from an open subsurface

The cocone on a surface extended from a cocone on an open subsurface whose values identify the
isotopies identified in the surface. A law holds at a family of discs because it holds at a family
in the subsurface joined to it by an isotopy, and every operation commutes with comparison along
that isotopy.

## Main definitions

* `Canon.DiscCocone.extend`: the extended cocone.
-/

open CategoryTheory Limits MonoidalCategory
open scoped unitInterval

noncomputable section

namespace Canon

universe w v u vE uE uM

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M} {U : Set M} {hU : IsOpen U}
  [∀ r, (DiscEmbeddings.openFunctor (o := o) hU r).Full]
  [∀ r, (DiscEmbeddings.openFunctor (o := o) hU r).EssSurj]
  {τ : DiscCocone k A E (o.restrict hU)} (hτ : τ.RespectsInclusion hU)

namespace DiscCocone

/-- The extended renumbering. -/
abbrev extendRelabel {r : ℕ} (g : Equiv.Perm (Fin r)) :
    FundamentalGroupoid.map (DiscConfiguration.relabel g).precomp ⋙ extendValue hτ r ⋙
      (Functor.whiskeringLeft _ _ E).obj (DiscTuple.relabel A g) ≅ extendValue hτ r :=
  extendComparison hτ (DiscConfiguration.relabel g) _ (𝟭 _) (τ.relabel g)

/-- The extended splitting. -/
abbrev extendFuse (r : ℕ) :
    FundamentalGroupoid.map (DiscConfiguration.pair r).precomp ⋙ extendValue hτ (r + 2) ≅
      extendValue hτ (r + 1) ⋙ (Functor.whiskeringLeft _ _ E).obj (DiscTuple.merge A r) :=
  extendComparison hτ (DiscConfiguration.pair r) (𝟭 _) _ (τ.fuse r)

/-- The extended forgetting. -/
abbrev extendUnit (r : ℕ) :
    FundamentalGroupoid.map (DiscConfiguration.drop r).precomp ⋙ extendValue hτ r ≅
      extendValue hτ (r + 1) ⋙ (Functor.whiskeringLeft _ _ E).obj (DiscTuple.addUnit A r) :=
  extendComparison hτ (DiscConfiguration.drop r) (𝟭 _) _ (τ.unit r)

variable {r : ℕ}

/-- Renumbering commutes with comparison. -/
theorem compareAlong_relabelAt {g : Equiv.Perm (Fin r)} {x' : DiscEmbeddings (o.restrict hU) r}
    {x : DiscEmbeddings o r} (q : Path (DiscEmbeddings.includeOpen hU x') x) (X : Fin r → A) :
    DiscValue.relabelAt (τ.relabel g) x' X ≪≫ compareAlong hτ q X =
      compareAlong hτ (q.map (DiscConfiguration.relabel g).precomp.continuous) (X ∘ g) ≪≫
        DiscValue.relabelAt (extendRelabel hτ g) x X :=
  (Iso.ext ((Category.assoc _ _ _).trans
    (extendComparison_comm hτ (DiscConfiguration.relabel g)
      ((Functor.whiskeringLeft _ _ E).obj (DiscTuple.relabel A g)) (𝟭 _) (τ.relabel g) q X))).symm

/-- Splitting commutes with comparison. -/
theorem compareAlong_fuseAt {x' : DiscEmbeddings (o.restrict hU) (r + 1)}
    {x : DiscEmbeddings o (r + 1)} (q : Path (DiscEmbeddings.includeOpen hU x') x)
    (X : Fin (r + 2) → A) :
    DiscValue.fuseAt τ.fuse x' X ≪≫ compareAlong hτ q ((DiscTuple.merge A r).obj X) =
      compareAlong hτ (q.map (DiscConfiguration.pair r).precomp.continuous) X ≪≫
        DiscValue.fuseAt (extendFuse hτ) x X :=
  (Iso.ext ((Category.assoc _ _ _).trans
    (extendComparison_comm hτ (DiscConfiguration.pair r) (𝟭 _)
      ((Functor.whiskeringLeft _ _ E).obj (DiscTuple.merge A r)) (τ.fuse r) q X))).symm

/-- Forgetting commutes with comparison. -/
theorem compareAlong_unitAt {x' : DiscEmbeddings (o.restrict hU) (r + 1)}
    {x : DiscEmbeddings o (r + 1)} (q : Path (DiscEmbeddings.includeOpen hU x') x)
    (X : Fin r → A) :
    DiscValue.unitAt τ.unit x' X ≪≫ compareAlong hτ q (Fin.cons (𝟙_ A) X) =
      compareAlong hτ (q.map (DiscConfiguration.drop r).precomp.continuous) X ≪≫
        DiscValue.unitAt (extendUnit hτ) x X :=
  (Iso.ext ((Category.assoc _ _ _).trans
    (extendComparison_comm hτ (DiscConfiguration.drop r) (𝟭 _)
      ((Functor.whiskeringLeft _ _ E).obj (DiscTuple.addUnit A r)) (τ.unit r) q X))).symm

/-- Transport along an isotopy in the subsurface commutes with the identification of values. -/
theorem extendIso_transport {x' y' : DiscEmbeddings (o.restrict hU) r} (p : Path x' y')
    (X : Fin r → A) :
    τ.value.transport p X ≪≫ (((extendIso hτ r).app ⟨y'⟩).app X).symm =
      (((extendIso hτ r).app ⟨x'⟩).app X).symm ≪≫
        (extendValue hτ).transport (p.map (DiscEmbeddings.includeOpen hU).continuous) X :=
  Iso.ext (congr_app ((extendIso hτ r).inv.naturality (X := ⟨x'⟩) (Y := ⟨y'⟩)
    (Path.Homotopic.Quotient.mk p)) X)

/-- Motions of small discs commute with comparison. -/
theorem compareAlong_transportMotion {s : ℕ} (m : DiscMotion s r)
    {e' : DiscEmbeddings (o.restrict hU) r} {e : DiscEmbeddings o r}
    (p : Path (DiscEmbeddings.includeOpen hU e') e) {x y : DiscEmbeddings o s}
    {x' y' : DiscEmbeddings (o.restrict hU) s} (hx : (m.config 0).precomp e = x)
    (hy : (m.config 1).precomp e = y) (hx' : (m.config 0).precomp e' = x')
    (hy' : (m.config 1).precomp e' = y') (q : Path (DiscEmbeddings.includeOpen hU y') y)
    (hq : ∀ t, q t = (m.config 1).precomp (p t)) (X : Fin s → A) :
    τ.value.transportMotion m e' hx' hy' X ≪≫ compareAlong hτ q X =
      compareAlong hτ ((p.map (m.config 0).precomp.continuous).cast
          (congrArg (DiscEmbeddings.includeOpen hU) hx'.symm) hx.symm) X ≪≫
        (extendValue hτ).transportMotion m e hx hy X := by
  subst hx hy hx' hy'
  obtain rfl : q = p.map (m.config 1).precomp.continuous := Path.ext (funext hq)
  have : LocallyCompactSpace PlaneDisc := Metric.isOpen_ball.locallyCompactSpace
  let F : ContinuousMap.Homotopy (m.config 0).precomp ((m.config 1).precomp :
      C(DiscEmbeddings o r, DiscEmbeddings o s)) :=
    { toFun := fun z => (m.config z.1).precomp z.2
      continuous_toFun := by
        refine continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
        exact (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).eval
          (m.continuous_toFun.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }
  have h : Path.Homotopic.Quotient.mk (((p.map (m.config 0).precomp.continuous)).trans
      (m.path e rfl rfl)) = Path.Homotopic.Quotient.mk
        (((m.path e' rfl rfl).map (DiscEmbeddings.includeOpen hU).continuous).trans
          (p.map (m.config 1).precomp.continuous)) :=
    Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt F p)
  have h' := congr_app (congrArg (fun g => (extendValue hτ s).map
    (X := ⟨DiscEmbeddings.includeOpen hU ((m.config 0).precomp e')⟩)
    (Y := ⟨(m.config 1).precomp e⟩) g) h) X
  have h₁ := congr_app ((extendValue hτ s).map_comp
    (X := ⟨DiscEmbeddings.includeOpen hU ((m.config 0).precomp e')⟩)
    (Y := ⟨(m.config 0).precomp e⟩) (Z := ⟨(m.config 1).precomp e⟩)
    (Path.Homotopic.Quotient.mk (p.map (m.config 0).precomp.continuous))
    (Path.Homotopic.Quotient.mk (m.path e rfl rfl))) X
  have h₂ := congr_app ((extendValue hτ s).map_comp
    (X := ⟨DiscEmbeddings.includeOpen hU ((m.config 0).precomp e')⟩)
    (Y := ⟨DiscEmbeddings.includeOpen hU ((m.config 1).precomp e')⟩)
    (Z := ⟨(m.config 1).precomp e⟩)
    (Path.Homotopic.Quotient.mk
      ((m.path e' rfl rfl).map (DiscEmbeddings.includeOpen hU).continuous))
    (Path.Homotopic.Quotient.mk (p.map (m.config 1).precomp.continuous))) X
  have h₃ := congrArg Iso.hom (extendIso_transport hτ (m.path e' rfl rfl) X)
  exact (Iso.ext ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    ((h₁.symm.trans h').trans h₂)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h₃.symm).trans (Category.assoc _ _ _)))))).symm

omit [∀ r, (DiscEmbeddings.openFunctor (o := o) hU r).Full] in
/-- Every family of discs is joined to one in the subsurface. -/
theorem exists_path_fromIncludeOpen (e : DiscEmbeddings o r) :
    ∃ e' : DiscEmbeddings (o.restrict hU) r, Nonempty (Path (DiscEmbeddings.includeOpen hU e') e) :=
  let G := DiscEmbeddings.openFunctor (o := o) hU r
  let ⟨p, _⟩ := Path.Homotopic.Quotient.mk_surjective (G.objObjPreimageIso ⟨e⟩).hom
  ⟨(G.objPreimage ⟨e⟩).as, ⟨p⟩⟩

/-- Values at discs joined to discs of the subsurface, as functors of one variable. -/
theorem exists_iso_updateValue (e : DiscEmbeddings o r) (X : Fin r → A) (i : Fin r) :
    ∃ e' : DiscEmbeddings (o.restrict hU) r, Nonempty
      (DiscTuple.update X i ⋙ (τ.value r).obj ⟨e'⟩ ≅
        DiscTuple.update X i ⋙ (extendValue hτ r).obj ⟨e⟩) := by
  obtain ⟨e', ⟨p⟩⟩ := exists_path_fromIncludeOpen (hU := hU) e
  exact ⟨e', ⟨Functor.isoWhiskerLeft _ (((extendIso hτ r).app ⟨e'⟩).symm ≪≫
    (extendValue hτ r).mapIso (asIso (X :=
        FundamentalGroupoid.mk (DiscEmbeddings.includeOpen hU e'))
      (Y := FundamentalGroupoid.mk e)
      (Path.Homotopic.Quotient.mk p)))⟩⟩

/-- The cocone on the surface extended from one on an open subsurface. -/
def extend : DiscCocone k A E o :=
  ofComparison (τ := τ) (V := extendValue hτ) (compareAlong hτ) (extendRelabel hτ) (extendFuse hτ)
    (extendUnit hτ) (fun _ e => exists_path_fromIncludeOpen e) (exists_iso_updateValue hτ)
    (compareAlong_relabelAt hτ) (compareAlong_fuseAt hτ) (compareAlong_unitAt hτ)
    (compareAlong_mapIso hτ) (compareAlong_transportMotion hτ)

end DiscCocone

end Canon

end
