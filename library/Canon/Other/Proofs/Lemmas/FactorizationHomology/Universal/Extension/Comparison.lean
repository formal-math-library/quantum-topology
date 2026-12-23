import Canon.Other.Proofs.FactorizationHomology.Balanced
import Canon.Other.Proofs.Lemmas.FactorizationHomology.OpenSubsurface

/-!
# Cocones compared with one on an open subsurface

Operations on values at all families of discs of a surface form a cocone as soon as every family is
joined by an isotopy to one of an open subsurface and comparison along isotopies turns the
operations into those of a cocone there.

## Main definitions

* `Canon.DiscCocone.ofComparison`: the cocone on the surface.
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Canon.DiscCocone

universe w v u vE uE uM

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M} {U : Set M} {hU : IsOpen U}
  {τ : DiscCocone k A E (o.restrict hU)} {V : DiscValue A E o}
  (κ : ∀ {r : ℕ} {x' : DiscEmbeddings (o.restrict hU) r} {x : DiscEmbeddings o r}
    (_ : Path (DiscEmbeddings.includeOpen hU x') x) (X : Fin r → A),
    τ.value.obj x' X ≅ V.obj x X)

omit [Preadditive E] in
/-- Comparisons compose. -/
theorem compare_trans {X' Y' Z' X Y Z : E} {a : X' ≅ X} {b : Y' ≅ Y} {c : Z' ≅ Z}
    {f : X ≅ Y} {g : Y ≅ Z} {f' : X' ≅ Y'} {g' : Y' ≅ Z'} (hg : g' ≪≫ c = b ≪≫ g)
    (hf : f' ≪≫ b = a ≪≫ f) : (f' ≪≫ g') ≪≫ c = a ≪≫ f ≪≫ g := by
  rw [Iso.trans_assoc, hg, ← Iso.trans_assoc, hf, Iso.trans_assoc]

/-- An equation holds at discs when it holds at discs of the subsurface joined to them. -/
theorem eq_of_compare {s t : ℕ} {e' : DiscEmbeddings (o.restrict hU) t} {e : DiscEmbeddings o t}
    (p : Path (DiscEmbeddings.includeOpen hU e') e) {x' : DiscEmbeddings (o.restrict hU) s}
    {x : DiscEmbeddings o s} {qL qR : Path (DiscEmbeddings.includeOpen hU x') x} {X : Fin s → A}
    {X' : Fin t → A} {f g : V.obj x X ≅ V.obj e X'}
    {f' g' : τ.value.obj x' X ≅ τ.value.obj e' X'} (h : f' = g')
    (hf : f' ≪≫ κ p X' = κ qL X ≪≫ f) (hg : g' ≪≫ κ p X' = κ qR X ≪≫ g)
    (hq : ∀ t, qL t = qR t) : f = g := by
  obtain rfl : qL = qR := Path.ext (funext hq)
  exact Iso.ext ((cancel_epi (κ qL X).hom).1
    (congrArg Iso.hom (hf.symm.trans ((congrArg (· ≪≫ _) h).trans hg))))

/-- Comparison commutes with equalities of discs and objects. -/
theorem compare_cast {r : ℕ} {x' y' : DiscEmbeddings (o.restrict hU) r} {x y : DiscEmbeddings o r}
    {X X' : Fin r → A} (q : Path (DiscEmbeddings.includeOpen hU y') y) (he : x = y)
    (he' : x' = y') (hX : X = X') :
    τ.value.cast he' hX ≪≫ κ q X' =
      κ (q.cast (congrArg (DiscEmbeddings.includeOpen hU) he') he) X ≪≫ V.cast he hX := by
  subst he he' hX
  exact (Iso.refl_trans _).trans (Iso.trans_refl _).symm

variable
  (R : ∀ {r : ℕ} (g : Equiv.Perm (Fin r)),
    FundamentalGroupoid.map (DiscConfiguration.relabel g).precomp ⋙ V r ⋙
      (Functor.whiskeringLeft _ _ E).obj (DiscTuple.relabel A g) ≅ V r)
  (F : ∀ r, FundamentalGroupoid.map (DiscConfiguration.pair r).precomp ⋙ V (r + 2) ≅
    V (r + 1) ⋙ (Functor.whiskeringLeft _ _ E).obj (DiscTuple.merge A r))
  (N : ∀ r, FundamentalGroupoid.map (DiscConfiguration.drop r).precomp ⋙ V r ≅
    V (r + 1) ⋙ (Functor.whiskeringLeft _ _ E).obj (DiscTuple.addUnit A r))
  (hpath : ∀ (r : ℕ) (e : DiscEmbeddings o r),
    ∃ e' : DiscEmbeddings (o.restrict hU) r, Nonempty (Path (DiscEmbeddings.includeOpen hU e') e))
  (hiso : ∀ {r : ℕ} (e : DiscEmbeddings o r) (X : Fin r → A) (i : Fin r),
    ∃ e' : DiscEmbeddings (o.restrict hU) r, Nonempty
      (DiscTuple.update X i ⋙ (τ.value r).obj ⟨e'⟩ ≅
        DiscTuple.update X i ⋙ (V r).obj ⟨e⟩))
  (hR : ∀ {r : ℕ} {g : Equiv.Perm (Fin r)} {x' : DiscEmbeddings (o.restrict hU) r}
    {x : DiscEmbeddings o r} (q : Path (DiscEmbeddings.includeOpen hU x') x) (X : Fin r → A),
    DiscValue.relabelAt (τ.relabel g) x' X ≪≫ κ q X =
      κ (q.map (DiscConfiguration.relabel g).precomp.continuous) (X ∘ g) ≪≫
        DiscValue.relabelAt (R g) x X)
  (hF : ∀ {r : ℕ} {x' : DiscEmbeddings (o.restrict hU) (r + 1)} {x : DiscEmbeddings o (r + 1)}
    (q : Path (DiscEmbeddings.includeOpen hU x') x) (X : Fin (r + 2) → A),
    DiscValue.fuseAt τ.fuse x' X ≪≫ κ q ((DiscTuple.merge A r).obj X) =
      κ (q.map (DiscConfiguration.pair r).precomp.continuous) X ≪≫ DiscValue.fuseAt F x X)
  (hU' : ∀ {r : ℕ} {x' : DiscEmbeddings (o.restrict hU) (r + 1)} {x : DiscEmbeddings o (r + 1)}
    (q : Path (DiscEmbeddings.includeOpen hU x') x) (X : Fin r → A),
    DiscValue.unitAt τ.unit x' X ≪≫ κ q (Fin.cons (𝟙_ A) X) =
      κ (q.map (DiscConfiguration.drop r).precomp.continuous) X ≪≫ DiscValue.unitAt N x X)
  (hI : ∀ {r : ℕ} {x' : DiscEmbeddings (o.restrict hU) r} {x : DiscEmbeddings o r}
    (q : Path (DiscEmbeddings.includeOpen hU x') x) {X X' : Fin r → A} (f : X ≅ X'),
    τ.value.mapIso x' f ≪≫ κ q X' = κ q X ≪≫ V.mapIso x f)
  (hM : ∀ {r s : ℕ} (m : DiscMotion s r) {e' : DiscEmbeddings (o.restrict hU) r}
    {e : DiscEmbeddings o r} (p : Path (DiscEmbeddings.includeOpen hU e') e)
    {x y : DiscEmbeddings o s} {x' y' : DiscEmbeddings (o.restrict hU) s}
    (hx : (m.config 0).precomp e = x) (hy : (m.config 1).precomp e = y)
    (hx' : (m.config 0).precomp e' = x') (hy' : (m.config 1).precomp e' = y')
    (q : Path (DiscEmbeddings.includeOpen hU y') y)
    (_ : ∀ t, q t = (m.config 1).precomp (p t)) (X : Fin s → A),
    τ.value.transportMotion m e' hx' hy' X ≪≫ κ q X =
      κ ((p.map (m.config 0).precomp.continuous).cast
          (congrArg (DiscEmbeddings.includeOpen hU) hx'.symm) hx.symm) X ≪≫
        V.transportMotion m e hx hy X)

include hpath hiso hR hF hU' hI hM in
/-- The cocone on the surface of operations compared with those of one on an open subsurface. -/
def ofComparison : DiscCocone k A E o where
  value := V
  relabel g := R g
  fuse := F
  unit := N
  preservesColimits e X i := by
    obtain ⟨e', ⟨φ⟩⟩ := hiso e X i
    have := τ.preservesColimits e' X i
    exact preservesColimits_of_natIso φ
  additive e X i := by
    obtain ⟨e', ⟨φ⟩⟩ := hiso e X i
    have := τ.additive e' X i
    exact Functor.additive_of_iso φ
  linear e X i := by
    obtain ⟨e', ⟨φ⟩⟩ := hiso e X i
    have := τ.additive e' X i
    have := τ.linear e' X i
    exact Functor.linear_of_iso k φ
  relabel_one e X := by
    obtain ⟨e', ⟨p⟩⟩ := hpath _ e
    refine eq_of_compare κ (qL := ?_) (qR := ?_) p (τ.relabel_one e' X) ?_ ?_ ?_
    repeat' first
      | exact hR _ _
      | exact compare_cast κ _ _ _ _
      | exact fun t => (DiscConfiguration.relabel_one_precomp (p t)).symm
      | exact fun t => DiscConfiguration.relabel_one_precomp (p t)
  relabel_mul g g' e X := by
    obtain ⟨e', ⟨p⟩⟩ := hpath _ e
    refine eq_of_compare κ (qL := ?_) (qR := ?_) p (τ.relabel_mul g g' e' X) ?_ ?_ ?_
    repeat' first
      | exact hR _ _
      | exact compare_cast κ _ _ _ _
      | exact fun t => (DiscConfiguration.relabel_mul_precomp g g' (p t)).symm
      | exact fun t => DiscConfiguration.relabel_mul_precomp g g' (p t)
      | refine compare_trans (b := ?_) ?_ ?_
  fuse_relabel g e X := by
    obtain ⟨e', ⟨p⟩⟩ := hpath _ e
    refine eq_of_compare κ (qL := ?_) (qR := ?_) p (τ.fuse_relabel g e' X) ?_ ?_ ?_
    repeat' first
      | exact hR _ _
      | exact hF _ _
      | exact compare_cast κ _ _ _ _
      | exact fun t => (DiscConfiguration.pair_relabel g (p t)).symm
      | exact fun t => DiscConfiguration.pair_relabel g (p t)
      | refine compare_trans (b := ?_) ?_ ?_
  unit_relabel g e X := by
    obtain ⟨e', ⟨p⟩⟩ := hpath _ e
    refine eq_of_compare κ (qL := ?_) (qR := ?_) p (τ.unit_relabel g e' X) ?_ ?_ ?_
    repeat' first
      | exact hR _ _
      | exact hU' _ _
      | exact compare_cast κ _ _ _ _
      | exact fun t => (DiscConfiguration.drop_relabel g (p t)).symm
      | exact fun t => DiscConfiguration.drop_relabel g (p t)
      | refine compare_trans (b := ?_) ?_ ?_
  fuse_fuse e a b c d T := by
    obtain ⟨e', ⟨p⟩⟩ := hpath _ e
    refine eq_of_compare κ (qL := ?_) (qR := ?_) p (τ.fuse_fuse e' a b c d T) ?_ ?_ ?_
    repeat' first
      | exact hR _ _
      | exact hF _ _
      | exact compare_cast κ _ _ _ _
      | exact fun t => (DiscConfiguration.pair_pair (p t)).symm
      | exact fun t => DiscConfiguration.pair_pair (p t)
      | refine compare_trans (b := ?_) ?_ ?_
  unit_unit e T := by
    obtain ⟨e', ⟨p⟩⟩ := hpath _ e
    refine eq_of_compare κ (qL := ?_) (qR := ?_) p (τ.unit_unit e' T) ?_ ?_ ?_
    repeat' first
      | exact hR _ _
      | exact hU' _ _
      | exact compare_cast κ _ _ _ _
      | exact fun t => (DiscConfiguration.drop_drop (p t)).symm
      | exact fun t => DiscConfiguration.drop_drop (p t)
      | refine compare_trans (b := ?_) ?_ ?_
  fuse_unit e a b T := by
    obtain ⟨e', ⟨p⟩⟩ := hpath _ e
    refine eq_of_compare κ (qL := ?_) (qR := ?_) p (τ.fuse_unit e' a b T) ?_ ?_ ?_
    repeat' first
      | exact hR _ _
      | exact hF _ _
      | exact hU' _ _
      | exact compare_cast κ _ _ _ _
      | exact fun t => (DiscConfiguration.pair_drop (p t)).symm
      | exact fun t => DiscConfiguration.pair_drop (p t)
      | refine compare_trans (b := ?_) ?_ ?_
  fuse_assoc e a b c T := by
    obtain ⟨e', ⟨p⟩⟩ := hpath _ e
    refine eq_of_compare κ (qL := ?_) (qR := ?_) p (τ.fuse_assoc e' a b c T) ?_ ?_ ?_
    repeat' first
      | exact hR _ _
      | exact hF _ _
      | exact hI _ _
      | refine hM _ p _ _ _ _ _ ?_ _
      | exact compare_cast κ _ _ _ _
      | exact fun t => (DiscMotion.assoc_zero (p t)).symm
      | exact fun t => DiscMotion.assoc_zero (p t)
      | exact fun t => (DiscMotion.assoc_one (p t)).symm
      | exact fun t => DiscMotion.assoc_one (p t)
      | refine compare_trans (b := ?_) ?_ ?_
  fuse_unit_left e a T := by
    obtain ⟨e', ⟨p⟩⟩ := hpath _ e
    refine eq_of_compare κ (qL := ?_) (qR := ?_) p (τ.fuse_unit_left e' a T) ?_ ?_ ?_
    repeat' first
      | exact hU' _ _
      | exact hF _ _
      | exact hI _ _
      | refine hM _ p _ _ _ _ _ ?_ _
      | exact fun t => (DiscMotion.grow_one_zero (p t)).symm
      | exact fun t => DiscMotion.grow_one_zero (p t)
      | exact fun t => (DiscMotion.grow_one 1 norm_one (p t)).symm
      | exact fun t => DiscMotion.grow_one 1 norm_one (p t)
      | refine compare_trans (b := ?_) ?_ ?_
  fuse_unit_right e a T := by
    obtain ⟨e', ⟨p⟩⟩ := hpath _ e
    refine eq_of_compare κ (qL := ?_) (qR := ?_) p (τ.fuse_unit_right e' a T) ?_ ?_ ?_
    repeat' first
      | exact hR _ _
      | exact hU' _ _
      | exact hF _ _
      | exact hI _ _
      | refine hM _ p _ _ _ _ _ ?_ _
      | exact compare_cast κ _ _ _ _
      | exact fun t => (DiscMotion.grow_neg_one_zero (p t)).symm
      | exact fun t => DiscMotion.grow_neg_one_zero (p t)
      | exact fun t => (DiscMotion.grow_one (-1) (by simp) (p t)).symm
      | exact fun t => DiscMotion.grow_one (-1) (by simp) (p t)
      | refine compare_trans (b := ?_) ?_ ?_
  fuse_braiding e a b T := by
    obtain ⟨e', ⟨p⟩⟩ := hpath _ e
    refine eq_of_compare κ (qL := ?_) (qR := ?_) p (τ.fuse_braiding e' a b T) ?_ ?_ ?_
    repeat' first
      | exact hR _ _
      | exact hF _ _
      | exact hI _ _
      | refine hM _ p _ _ _ _ _ ?_ _
      | exact compare_cast κ _ _ _ _
      | exact fun t => (DiscMotion.halfTurn_zero (p t)).symm
      | exact fun t => DiscMotion.halfTurn_zero (p t)
      | exact fun t => (DiscMotion.halfTurn_one (p t)).symm
      | exact fun t => DiscMotion.halfTurn_one (p t)
      | refine compare_trans (b := ?_) ?_ ?_
  turn_twist e a T := by
    obtain ⟨e', ⟨p⟩⟩ := hpath _ e
    refine eq_of_compare κ (qL := ?_) (qR := ?_) p (τ.turn_twist e' a T) ?_ ?_ ?_
    repeat' first
      | exact hI _ _
      | refine hM _ p _ _ _ _ _ ?_ _
      | exact fun t => (DiscMotion.fullTurn_zero (p t)).symm
      | exact fun t => DiscMotion.fullTurn_zero (p t)
      | exact fun t => (DiscMotion.fullTurn_one (p t)).symm
      | exact fun t => DiscMotion.fullTurn_one (p t)

end Canon.DiscCocone

end
