import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternModel.BesideRows
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternModel.Generators

/-!
# The comparison at the crossings of bands

If the comparison of two cocones on the surface of a gluing pattern commutes with the loops of the
standard pair round the handles, it commutes with their crossing pieces. Splitting the waiting
disc again and again, or forgetting it, carries this to a row beside the crossing disc, so every
crossing of a band preserves the comparison.

See more: Ben-Zvi, Brochier, Jordan, *Integrating quantum groups over surfaces*, Section 5.2.

## Main results

* `Canon.GluingPattern.preserved_crossingPath`
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

namespace DiscCocone.Comparable

universe w v u uE uM

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{v} E] [Preadditive E] [Linear k E]
  {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M} {σ σ' : DiscCocone k A E o}
  {C : ∀ r (x : FundamentalGroupoid (DiscEmbeddings o r)),
    (σ.value r).obj x ⟶ (σ'.value r).obj x}
  {r s t : ℕ} {f : C(DiscEmbeddings o r, DiscEmbeddings o s)}
  {g : C(DiscEmbeddings o r, DiscEmbeddings o t)} {X : Fin s → A} {Y : Fin t → A}
  {α : ∀ e, σ.value.obj (f e) X ≅ σ.value.obj (g e) Y}
  {α' : ∀ e, σ'.value.obj (f e) X ≅ σ'.value.obj (g e) Y}

/-- Natural operations comparable at the end of an isotopy with comparable transports are
comparable at its start. -/
theorem transfer_symm (hα : DiscValue.IsIsotopyNatural f g α)
    (hα' : DiscValue.IsIsotopyNatural f g α') {e e' : DiscEmbeddings o r} (p : Path e e')
    (h : Comparable C (α e') (α' e'))
    (hf : Comparable C (σ.value.transport (p.map f.continuous) X)
      (σ'.value.transport (p.map f.continuous) X))
    (hg : Comparable C (σ.value.transport (p.map g.continuous) Y)
      (σ'.value.transport (p.map g.continuous) Y)) :
    Comparable C (α e) (α' e) := by
  refine Comparable.of_trans_right (β := σ.value.transport (p.map g.continuous) Y)
    (β' := σ'.value.transport (p.map g.continuous) Y) ?_ hg
  have h₁ : α e ≪≫ σ.value.transport (p.map g.continuous) Y =
      σ.value.transport (p.map f.continuous) X ≪≫ α e' := Iso.ext (hα p).symm
  have h₂ : α' e ≪≫ σ'.value.transport (p.map g.continuous) Y =
      σ'.value.transport (p.map f.continuous) X ≪≫ α' e' := Iso.ext (hα' p).symm
  exact .of_eq h₁ h₂ (hf.trans h)

end DiscCocone.Comparable

namespace GluingPattern

open DiscCocone (comparablePaths ComparableFuse Comparable)
open ModuleCocone (standard)

universe w v u uE

variable {n : ℕ} {P : GluingPattern n} {k : Type w} [CommRing k] {A : Type u} [Category.{v} A]
  [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{v} E] [Preadditive E] [Linear k E]
  {σ σ' : DiscCocone k A E P.orientation}
  {η : σ.oneDisc P.frontDisc ⟶ σ'.oneDisc P.frontDisc} {q r s : ℕ} {a : Fin n}

/-- Isotopies through equal families are comparable together. -/
theorem comparable_transport_congr {e e' f f' : DiscEmbeddings P.orientation r} {p : Path e e'}
    {p' : Path f f'} (h : ∀ t, p t = p' t)
    (hp : ∀ X, Comparable (comparison η) (σ.value.transport p' X) (σ'.value.transport p' X))
    (X : Fin r → A) :
    Comparable (comparison η) (σ.value.transport p X) (σ'.value.transport p X) := by
  obtain rfl : e = f := by rw [← p.source, h, p'.source]
  obtain rfl : e' = f' := by rw [← p.target, h, p'.target]
  obtain rfl : p = p' := Path.ext (funext h)
  exact hp X

/-- An isotopy of straight shadow is comparable at all labels. -/
theorem comparable_transport_of_straight {e e' : DiscEmbeddings P.orientation r} (p : Path e e')
    (h : ∃ h, pathHom (p.map (P.shadow r).continuous) =
      P.straightHom (P.shadow r e) (P.shadow r e') h) (X : Fin r → A) :
    Comparable (comparison η) (σ.value.transport p X) (σ'.value.transport p X) := by
  obtain ⟨h, e⟩ := h
  exact (DiscCocone.comparablePaths_iff p).1
    (comparablePaths_of_straight _ h ((map_pathHom _ p).trans e)) X

/-- Exchanging the two discs keeps comparability. -/
theorem comparable_transport_swap {e e' : DiscEmbeddings P.orientation 2} (p : Path e e')
    (hp : ∀ X, Comparable (comparison η) (σ.value.transport p X) (σ'.value.transport p X))
    (X : Fin 2 → A) :
    Comparable (comparison η)
      (σ.value.transport (p.map (DiscConfiguration.relabel (swapFirst 0)).precomp.continuous) X)
      (σ'.value.transport
        (p.map (DiscConfiguration.relabel (swapFirst 0)).precomp.continuous) X) := by
  obtain ⟨Y, rfl⟩ : ∃ Y : Fin 2 → A, Y ∘ swapFirst 0 = X :=
    ⟨X ∘ (swapFirst 0).symm, by simp [Function.comp_assoc]⟩
  refine Comparable.map (DiscValue.isIsotopyNatural_relabelAt (σ.relabel _) Y)
    (DiscValue.isIsotopyNatural_relabelAt (σ'.relabel _) Y) p
    (comparableRelabel_comparison η _ _ Y) (comparableRelabel_comparison η _ _ Y) ?_
  exact comparable_transport_congr (p' := p) (fun _ => rfl) hp Y

theorem isBesideRow_swap : (DiscConfiguration.relabel (swapFirst 0)).IsBesideRow (Fin.last 1) where
  toIsRow := DiscConfiguration.isRow_relabel _
  target_self := rfl
  centre_self := rfl
  target_of_ne i hi := by
    obtain rfl : i = 0 := by
      have := Fin.val_ne_iff.2 hi
      exact Fin.ext (by simp at this ⊢; omega)
    rfl
  re_centre_lt i l hi hl hil := by
    have := Fin.val_ne_iff.2 hi
    have := Fin.val_ne_iff.2 hl
    have := Fin.lt_def.1 hil
    simp only [Fin.val_last] at *
    omega

theorem isBesideRow_swap_drop : ((DiscConfiguration.relabel (swapFirst 0)).comp
    (DiscConfiguration.drop 1)).IsBesideRow (Fin.last 0) where
  toIsRow := (DiscConfiguration.isRow_relabel _).comp (DiscConfiguration.isRow_drop 1)
  target_self := rfl
  centre_self := by simp [DiscConfiguration.comp, DiscConfiguration.drop, DiscConfiguration.relabel]
  target_of_ne i hi := absurd (Subsingleton.elim (α := Fin 1) i (Fin.last 0)) hi
  re_centre_lt i _ hi _ _ := absurd (Subsingleton.elim (α := Fin 1) i (Fin.last 0)) hi

/-- Splitting the first disc keeps the others apart from the last. -/
theorem target_pair_ne_last {i : Fin (s + 3)} (hi : i ≠ Fin.last _) :
    (DiscConfiguration.pair s.succ).target i ≠ Fin.last (s + 1) := fun e => hi (by
  induction i using Fin.cases with
  | zero => simp [DiscConfiguration.pair, Fin.ext_iff] at e
  | succ i =>
    simp [DiscConfiguration.pair] at e
    simp [e])

/-- Splitting the first waiting disc beside the looping one gives such a row again. -/
theorem isBesideRow_comp_pair {K : DiscConfiguration (s + 2) 2} (hK : K.IsBesideRow (Fin.last _)) :
    (K.comp (DiscConfiguration.pair s.succ)).IsBesideRow (Fin.last _) where
  toIsRow := hK.toIsRow.comp (DiscConfiguration.isRow_pair _)
  target_self := by
    rw [← Fin.succ_last]
    exact hK.target_self
  centre_self := by
    rw [← Fin.succ_last, ← Fin.succ_last]
    simp [DiscConfiguration.comp, DiscConfiguration.pair, hK.centre_self, Fin.succ_last]
  target_of_ne i hi := hK.target_of_ne _ (target_pair_ne_last hi)
  re_centre_lt i l hi hl hil := by
    have h₀ := hK.re_scale_pos 0
    have hsep (x : Fin (s + 2)) (hx : x ≠ Fin.last _) (hx0 : 0 < x) :
        (K.centre 0).re + (K.scale 0).re < (K.centre x).re := by
      have h := K.separated x 0 hx0.ne' ((hK.target_of_ne x hx).trans
        (hK.target_of_ne 0 (fun e => by simp [Fin.ext_iff] at e)).symm)
      rw [hK.norm_scale, hK.norm_scale, ← Complex.abs_re_eq_norm.2 (by simp [hK.im_centre]),
        Complex.sub_re] at h
      have := hK.re_centre_lt 0 x (fun e => by simp [Fin.ext_iff] at e) hx hx0
      rw [abs_of_pos (sub_pos.2 this)] at h
      linarith [hK.re_scale_pos x]
    revert hi hl hil
    refine Fin.cases ?_ (Fin.cases ?_ fun x => ?_) i <;>
      refine Fin.cases ?_ (Fin.cases ?_ fun y => ?_) l <;> intro hi hl hil
    all_goals try exact absurd hil (lt_irrefl _)
    all_goals try exact absurd hil (Fin.not_lt_zero _)
    all_goals try (exfalso; have := Fin.lt_def.1 hil; simp at this; done)
    · simp [DiscConfiguration.comp, DiscConfiguration.pair, hK.im_scale]
      linarith
    · have := hsep y.succ (target_pair_ne_last hl) (Fin.succ_pos y)
      simp [DiscConfiguration.comp, DiscConfiguration.pair, hK.im_scale]
      linarith
    · have := hsep y.succ (target_pair_ne_last hl) (Fin.succ_pos y)
      simp [DiscConfiguration.comp, DiscConfiguration.pair, hK.im_scale]
      linarith
    · have := hK.re_centre_lt x.succ y.succ (target_pair_ne_last hi) (target_pair_ne_last hl)
        (Fin.succ_lt_succ_iff.1 hil)
      simpa [DiscConfiguration.comp, DiscConfiguration.pair] using this

/-- Rows in the standard pair are rows in the front disc. -/
theorem exists_rowDiscs_eq_precomp_standard {K : DiscConfiguration q 2} (hK : K.IsRow) :
    ∃ c : DiscConfiguration q 1, c.IsRow ∧
      P.rowDiscs c = K.precomp (standard P.frontDisc 2).as := by
  obtain ⟨c, hc, -, e⟩ := P.exists_rowDiscs_eq_standard 1
  exact ⟨c.comp K, hc.comp hK,
    (DiscConfiguration.comp_precomp _ _ _).trans (congrArg _ e)⟩

section Beside

variable {K : DiscConfiguration (s + 1) 2} (hK : K.IsBesideRow (Fin.last _)) (L : P.FrontLift a)

include hK

/-- The shrinking is comparable beside a row. -/
theorem comparable_shrink (X : Fin (s + 1) → A) :
    Comparable (comparison η) (σ.value.transport (L.shrink.map K.precomp.continuous) X)
      (σ'.value.transport (L.shrink.map K.precomp.continuous) X) :=
  comparable_transport_of_straight _ ⟨_, L.pathHom_beside_shrink hK⟩ X

/-- The approach to the start is comparable beside a row. -/
theorem comparable_lower (X : Fin (s + 1) → A) :
    Comparable (comparison η) (σ.value.transport (L.lower.map K.precomp.continuous) X)
      (σ'.value.transport (L.lower.map K.precomp.continuous) X) :=
  comparable_transport_of_straight _ ⟨_, L.pathHom_beside_lower hK⟩ X

/-- The approach to the end is comparable beside a row. -/
theorem comparable_upper (X : Fin (s + 1) → A) :
    Comparable (comparison η) (σ.value.transport (L.upper.map K.precomp.continuous) X)
      (σ'.value.transport (L.upper.map K.precomp.continuous) X) :=
  comparable_transport_of_straight _ ⟨_, L.pathHom_beside_upper hK⟩ X

end Beside

/-- An operation natural in the families below rows beside the loop is comparable at both ends of
the crossing if it is over the standard pair. -/
theorem comparable_crossing_ends {K : DiscConfiguration (s + 1) 2} (hK : K.IsBesideRow (Fin.last _))
    {D : DiscConfiguration (q + 1) (s + 1)} (hKD : (K.comp D).IsBesideRow (Fin.last _))
    (L : P.FrontLift a)
    {X : Fin (q + 1) → A} {Y : Fin (s + 1) → A}
    {α : ∀ e, σ.value.obj (D.precomp e) X ≅ σ.value.obj e Y}
    {α' : ∀ e, σ'.value.obj (D.precomp e) X ≅ σ'.value.obj e Y}
    (hα : DiscValue.IsIsotopyNatural D.precomp (ContinuousMap.id _) α)
    (hα' : DiscValue.IsIsotopyNatural D.precomp (ContinuousMap.id _) α')
    (h : Comparable (comparison η) (α (K.precomp (standard P.frontDisc 2).as))
      (α' (K.precomp (standard P.frontDisc 2).as))) :
    Comparable (comparison η) (α (K.precomp L.start)) (α' (K.precomp L.start)) ∧
      Comparable (comparison η) (α (K.precomp L.stop)) (α' (K.precomp L.stop)) := by
  have hD {f f' : DiscEmbeddings P.orientation 2} (p : Path f f')
      (hp : ∀ Z, Comparable (comparison η)
        (σ.value.transport (p.map (K.comp D).precomp.continuous) Z)
        (σ'.value.transport (p.map (K.comp D).precomp.continuous) Z)) :=
    comparable_transport_congr (p := (p.map K.precomp.continuous).map D.precomp.continuous)
      (p' := p.map (K.comp D).precomp.continuous)
      (fun t => (DiscConfiguration.comp_precomp K D (p t)).symm) hp X
  have hid {f f' : DiscEmbeddings P.orientation (s + 1)} (p : Path f f')
      (hp : ∀ Z, Comparable (comparison η) (σ.value.transport p Z) (σ'.value.transport p Z)) :=
    comparable_transport_congr (p := p.map (ContinuousMap.id _).continuous) (p' := p)
      (fun _ => rfl) hp Y
  have hb := Comparable.transfer hα hα' (L.shrink.map K.precomp.continuous) h
    (hD _ (comparable_shrink hKD L)) (hid _ (comparable_shrink hK L))
  exact ⟨Comparable.transfer_symm hα hα' (L.lower.map K.precomp.continuous) hb
      (hD _ (comparable_lower hKD L)) (hid _ (comparable_lower hK L)),
    Comparable.transfer_symm hα hα' (L.upper.map K.precomp.continuous) hb
      (hD _ (comparable_upper hKD L)) (hid _ (comparable_upper hK L))⟩

/-- Commuting with the loop of the pair is commuting with its crossing piece. -/
theorem comparable_cross (L : P.FrontLift a)
    (h : comparablePaths (comparison η) 2 (P.discFrontLoop a)) (X : Fin 2 → A) :
    Comparable (comparison η) (σ.value.transport L.cross X) (σ'.value.transport L.cross X) := by
  have straight {e e' : DiscEmbeddings P.orientation 2} (p : Path e e')
      (hp : ∀ Z, Comparable (comparison η)
        (σ.value.transport (p.map (DiscConfiguration.relabel (swapFirst 0)).precomp.continuous) Z)
        (σ'.value.transport
          (p.map (DiscConfiguration.relabel (swapFirst 0)).precomp.continuous) Z)) :
      comparablePaths (comparison η) 2 (pathHom p) := by
    refine comparablePaths_of_relabel (swapFirst 0) _ ?_
    rw [map_pathHom]
    exact (DiscCocone.comparablePaths_iff _).2 hp
  have hS := straight _ (comparable_shrink isBesideRow_swap L)
  have hA₀ := straight _ (comparable_lower isBesideRow_swap L)
  have hA₁ := straight _ (comparable_upper isBesideRow_swap L)
  have hM : pathHom L.cross = pathHom L.lower ≫ inv (pathHom L.shrink) ≫ P.discFrontLoop a ≫
      pathHom L.shrink ≫ inv (pathHom L.upper) := by
    rw [L.eq_discFrontLoop]
    simp only [Category.assoc, IsIso.inv_hom_id_assoc, IsIso.hom_inv_id_assoc]
    erw [IsIso.inv_hom_id_assoc, IsIso.hom_inv_id, Category.comp_id]
  have hinv {x y : FundamentalGroupoid (DiscEmbeddings P.orientation 2)} (f : x ⟶ y)
      (hf : comparablePaths (comparison η) 2 f) : comparablePaths (comparison η) 2 (inv f) := by
    simpa [Groupoid.inv_eq_inv] using DiscCocone.comparablePaths_inv _ f hf
  refine (DiscCocone.comparablePaths_iff L.cross).1 ?_ X
  show comparablePaths (comparison η) 2 (pathHom L.cross)
  rw [hM]
  exact MorphismProperty.comp_mem _ _ _ hA₀ (MorphismProperty.comp_mem _ _ _ (hinv _ hS)
    (MorphismProperty.comp_mem _ _ _ h (MorphismProperty.comp_mem _ _ _ hS (hinv _ hA₁))))

/-- The crossing piece beside some row of every number of bystanders is comparable. -/
theorem exists_isBesideRow_comparable_cross (L : P.FrontLift a)
    (h : comparablePaths (comparison η) 2 (P.discFrontLoop a)) (s : ℕ) :
    ∃ K : DiscConfiguration (s + 1) 2, K.IsBesideRow (Fin.last s) ∧ ∀ X, Comparable (comparison η)
      (σ.value.transport (L.cross.map K.precomp.continuous) X)
      (σ'.value.transport (L.cross.map K.precomp.continuous) X) := by
  have h₁ := comparable_transport_swap L.cross (comparable_cross L h)
  rcases s with - | s
  · refine ⟨_, isBesideRow_swap_drop, comparable_transport_congr
      (p' := (L.cross.map (DiscConfiguration.relabel (swapFirst 0)).precomp.continuous).map
        (DiscConfiguration.drop 1).precomp.continuous)
      (fun t => DiscConfiguration.comp_precomp _ _ _) fun X => ?_⟩
    obtain ⟨c, hc, -, e⟩ := P.exists_rowDiscs_eq_standard 0
    have hstd := comparable_unitAt_rowDiscs (σ := σ) (σ' := σ') (η := η) hc X
    rw [e] at hstd
    obtain ⟨h₂, h₃⟩ := comparable_crossing_ends isBesideRow_swap
      (D := DiscConfiguration.drop 1) isBesideRow_swap_drop L
      (DiscValue.isIsotopyNatural_unitAt σ.unit X) (DiscValue.isIsotopyNatural_unitAt σ'.unit X)
      hstd
    exact Comparable.map (DiscValue.isIsotopyNatural_unitAt σ.unit X)
      (DiscValue.isIsotopyNatural_unitAt σ'.unit X) _ h₂ h₃
      (comparable_transport_congr (fun _ => rfl) h₁ _)
  induction s with
  | zero => exact ⟨_, isBesideRow_swap, h₁⟩
  | succ s ih =>
    obtain ⟨K, hK, hKc⟩ := ih
    refine ⟨_, isBesideRow_comp_pair hK, comparable_transport_congr
      (p' := (L.cross.map K.precomp.continuous).map
        (DiscConfiguration.pair s.succ).precomp.continuous)
      (fun t => DiscConfiguration.comp_precomp _ _ _) fun X => ?_⟩
    obtain ⟨c, hc, e⟩ := exists_rowDiscs_eq_precomp_standard (P := P) hK.toIsRow
    have hstd := comparableFuse_rowDiscs (σ := σ) (σ' := σ') (η := η) hc X
    rw [e] at hstd
    obtain ⟨h₂, h₃⟩ := comparable_crossing_ends hK (D := DiscConfiguration.pair s.succ)
      (isBesideRow_comp_pair hK) L (DiscValue.isIsotopyNatural_fuseAt σ.fuse X)
      (DiscValue.isIsotopyNatural_fuseAt σ'.fuse X) hstd
    exact Comparable.map (DiscValue.isIsotopyNatural_fuseAt σ.fuse X)
      (DiscValue.isIsotopyNatural_fuseAt σ'.fuse X) _ h₂ h₃
      (comparable_transport_congr (fun _ => rfl) hKc _)

/-- A point crossing a band among standard bystanders preserves the comparison. -/
theorem preserved_crossingPath (h : comparablePaths (comparison η) 2 (P.discFrontLoop a))
    {j : Fin r} {ν : Equiv.Perm (Fin r)}
    (hv : IsBystander j (HalfPlaneTuple.standard ν).1) :
    HoldsAlong (preserved η r) (P.crossingPath a hv) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by have := j.2; omega⟩
  let τ : Equiv.Perm (Fin (s + 1)) :=
    ((finSuccEquiv' (Fin.last s)).trans (finSuccEquiv' (ν.symm j)).symm).trans ν
  have hlast : τ (Fin.last s) = j := by simp [τ]
  have hsucc (l : Fin s) : ν.symm (τ l.castSucc) = (ν.symm j).succAbove l := by
    simp only [τ, Equiv.trans_apply, Equiv.symm_apply_apply, ← Fin.succAbove_last,
      finSuccEquiv'_succAbove, finSuccEquiv'_symm_some]
  let v : Fin (s + 1) → ℂ := (HalfPlaneTuple.standard ν).1 ∘ τ
  have hv' : IsBystander (Fin.last s) v := by
    refine ⟨((HalfPlaneTuple.standard ν).2.1.comp τ.injective).injOn, fun i _ => ?_⟩
    exact (HalfPlaneTuple.standard ν).2.2 (τ i)
  have hkey : HoldsAlong (preserved η (s + 1)) (P.crossingPath a hv') := by
    obtain ⟨L, -⟩ := P.nonempty_frontLift a one_pos
    obtain ⟨K, hK, hKc⟩ := exists_isBesideRow_comparable_cross L h s
    obtain ⟨h₀, h₁, e⟩ := L.pathHom_beside_cross hK
    refine holdsAlong_crossingPath_of_order (fun f hf => preserved_inv f hf)
      preserved_canonicalPath preserved_halfTurn a hv' (isBystander_besidePlaces hK L.pos)
      (fun i l hi hl hlt => ?_) (holdsAlong_of_lift _ _ hKc h₀ h₁ e)
    rcases lt_trichotomy i l with hil | hil | hil
    · exact lexKey_besidePlaces_lt hK L.pos hi hl hil
    · exact absurd hlt (hil ▸ lt_irrefl _)
    · obtain ⟨x, rfl⟩ := Fin.exists_castSucc_eq.2 hi
      obtain ⟨y, rfl⟩ := Fin.exists_castSucc_eq.2 hl
      refine absurd hlt (lt_asymm (lexKey_lt_lexKey.2 (.inl ?_)))
      simp only [v, Function.comp_apply, HalfPlaneTuple.standard, hsucc]
      simpa using Fin.strictMono_succAbove (ν.symm j) (Fin.castSucc_lt_castSucc_iff.1 hil)
  refine holdsAlong_of_subfamily τ _ ?_
  have e (t : unitInterval) : P.subfamily τ τ.injective (P.crossingFamily a hv t) =
      P.crossingFamily a hv' t := Subtype.ext (funext fun i => Prod.ext (by
    show (if τ i = j then _ else _) = (if i = Fin.last s then _ else _)
    simp only [← hlast, τ.injective.eq_iff]
    rfl) rfl)
  have key := HoldsAlong.pathCast (e 0) (e 1) hkey
  convert key using 1
  exact Path.ext (funext e)

end GluingPattern

end Canon

end
