import Canon.Lemmas.DerivedGeometry.MappingPrestack.PrestackTriples
import Canon.MainEquivalence.PushOff

/-!
# Free atlases of the bundles with a given push

Let `V₀` be the push of a bundle `V` for `M` along a section of a line. If the bundles of type `V`
and those of type `V₀` have free atlases, then so have the bundles of type `V` with a push to the
given free atlas of type `V₀`.

## Main results

* `MainEquivalence.IsFreeAtlas.exists_elements`: free atlases of the elements of a functor.
* `MainEquivalence.TypePush.exists_universal`: universal pushes.
* `MainEquivalence.TypePush.exists_isFreeAtlas_pushes`: free atlases of the bundles with a push.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry ClassicalLanglands
open LanglandsTheory.BunPicard

namespace MainEquivalence

section Elements

variable {k : Type u} [CommRing k] {C : Type*} [Category* C] {p : C ⥤ CommAlgCat.{u} k}

/-- Free atlases in terms of the arrows out of coproducts. -/
theorem isFreeAtlas_iff {b : C} : IsFreeAtlas p b ↔ ∀ a : C, ∃ (c : C) (i : a ⟶ c) (j : b ⟶ c)
    (n : ℕ) (x : Fin n → p.obj c), BunUnipotent.IsFreeExtension (p.map i) x ∧
      ∀ {d : C} (f : a ⟶ d) (g : b ⟶ d), ∃! h : c ⟶ d, i ≫ h = f ∧ j ≫ h = g := by
  refine forall_congr' fun a ↦ ⟨fun ⟨c, hc, n, x, hx⟩ ↦
    ⟨c.pt, c.inl, c.inr, n, x, hx, fun f g ↦ ?_⟩,
    fun ⟨c, i, j, n, x, hx, h⟩ ↦ ⟨.mk i j, BinaryCofan.IsColimit.mk _ (fun f g ↦ (h f g).choose)
      (fun f g ↦ (h f g).choose_spec.1.1) (fun f g ↦ (h f g).choose_spec.1.2)
        fun f g s h₁ h₂ ↦ (h f g).choose_spec.2 s ⟨h₁, h₂⟩, n, x, hx⟩⟩
  obtain ⟨h, h₁, h₂⟩ := BinaryCofan.IsColimit.desc' hc f g
  exact ⟨h, ⟨h₁, h₂⟩, fun h' hh ↦ BinaryCofan.IsColimit.hom_ext hc (hh.1.trans h₁.symm)
    (hh.2.trans h₂.symm)⟩

/-- **Free atlases of the elements of a functor** `Q`, if the objects under each object with an
element of `Q` have an initial one and its algebra is a polynomial algebra. -/
theorem IsFreeAtlas.exists_elements {Q : C ⥤ Type u} {a : C} (ha : IsFreeAtlas p a)
    (h : ∀ d : C, ∃ (w : C) (m : d ⟶ w) (q : Q.obj w) (n : ℕ) (x : Fin n → p.obj w),
      BunUnipotent.IsFreeExtension (p.map m) x ∧
        ∀ {e : C} (f : d ⟶ e) (r : Q.obj e), ∃! g : w ⟶ e, m ≫ g = f ∧ Q.map g q = r) :
    ∃ (z : Q.Elements) (m : a ⟶ z.1) (n : ℕ) (x : Fin n → p.obj z.1),
      IsFreeAtlas (CategoryOfElements.π Q ⋙ p) z ∧ IsFreeAtlas p z.1 ∧
        BunUnipotent.IsFreeExtension (p.map m) x := by
  obtain ⟨w, m, q, n, x, hx, hu⟩ := h a
  refine ⟨⟨w, q⟩, m, n, x, isFreeAtlas_iff.2 fun e ↦ ?_, isFreeAtlas_iff.2 fun d ↦ ?_, hx⟩
  · obtain ⟨c, i, j, n, y, hy, hc⟩ := isFreeAtlas_iff.1 ha e.1
    obtain ⟨f, ⟨hf, hf'⟩, -⟩ := hu j (Q.map i e.2)
    refine ⟨⟨c, Q.map i e.2⟩, ⟨i, rfl⟩, ⟨f, hf'⟩, n, y, hy, fun {t} g g' ↦ ?_⟩
    obtain ⟨s, ⟨hs, hs'⟩, hsu⟩ := hc g.1 (m ≫ g'.1)
    have hq : Q.map s (Q.map i e.2) = t.2 := by
      rw [← Functor.map_comp_apply, hs, g.2]
    refine ⟨⟨s, hq⟩, ⟨CategoryOfElements.ext _ _ _ hs, CategoryOfElements.ext _ _ _
      ((hu _ t.2).unique ⟨?_, ?_⟩ ⟨rfl, g'.2⟩)⟩, fun v hv ↦ CategoryOfElements.ext _ _ _
        (hsu _ ⟨congrArg (·.1) hv.1, ?_⟩)⟩
    · exact ((reassoc_of% hf) s).trans hs'
    · exact (Functor.map_comp_apply ..).trans ((congrArg (Q.map s) hf').trans hq)
    · rw [← hf, Category.assoc]
      exact congrArg (m ≫ ·.1) hv.2
  · obtain ⟨c, i, j, n, y, hy, hc⟩ := isFreeAtlas_iff.1 ha d
    obtain ⟨w', m', q', n', x', hx', hu'⟩ := h c
    obtain ⟨f, ⟨hf, hf'⟩, -⟩ := hu (j ≫ m') q'
    refine ⟨w', i ≫ m', f, n + n', _, (p.map_comp i m').symm ▸ hy.trans hx', fun {t} g g' ↦ ?_⟩
    obtain ⟨s, ⟨hs, hs'⟩, hsu⟩ := hc g (m ≫ g')
    obtain ⟨v, ⟨hv, hv'⟩, hvu⟩ := hu' s (Q.map g' q)
    refine ⟨v, ⟨by rw [Category.assoc, hv, hs], (hu _ (Q.map g' q)).unique ⟨?_, ?_⟩ ⟨rfl, rfl⟩⟩,
      fun v' hv' ↦ hvu _ ⟨hsu _ ⟨(Category.assoc ..).symm.trans hv'.1, ?_⟩, ?_⟩⟩
    · rw [reassoc_of% hf, hv, hs']
    · rw [Functor.map_comp_apply, hf', hv']
    · rw [← reassoc_of% hf, hv'.2]
    · rw [← hf', ← Functor.map_comp_apply, hv'.2]

end Elements

variable {k : Type u} [CommRing k] {X P M : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M]
  {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom]
  {c : Contraction P} {c' : Contraction M} {V V₀ : BunPoint X M}

/-- Maps out of a base change of a bundle of type `V`. -/
theorem BundlesOfType.existsUnique_hom_comp {a b d : BundlesOfType X π V} (m : a ⟶ b) (n : a ⟶ d)
    (g : b.right.algebra ⟶ d.right.algebra) (h : m.right.map ≫ g = n.right.map) :
    ∃! f : b ⟶ d, f.right.map = g ∧ m ≫ f = n := by
  obtain ⟨f, ⟨hf, hm⟩, hu⟩ : ∃! f : b.right ⟶ d.right, f.map = g ∧ m.right ≫ f = n.right :=
    (bunStack X P).existsUnique_hom_of_fac m.right g n.right h.symm
  refine ⟨StructuredArrow.homMk f ?_, ⟨hf, StructuredArrow.hom_ext _ _ hm⟩, fun f' h' ↦
    StructuredArrow.hom_ext _ _ (hu _ ⟨h'.1, congrArg StructuredArrow.Hom.right h'.2⟩)⟩
  rw [← StructuredArrow.w m, Category.assoc, ← Functor.map_comp, hm, StructuredArrow.w n]

namespace TypePush

variable {t : TypePush c' V V₀}

/-- The push to a bundle with a map to the given one. -/
def Push.precomp {E : BundlesOfType X π V} {E₀ E₁ : BundlesOfType X π V₀} (p : t.Push c E E₁)
    (n : E₀ ⟶ E₁) : t.Push c E E₀ where
  base := n.right.map ≫ p.base
  map_comp_base := (Category.assoc ..).symm.trans ((congrArg (· ≫ p.base)
    (congrArg (fun n ↦ n.map) (StructuredArrow.w n))).trans p.map_comp_base)
  map := { p.map.comp n.right.torsor with
    hom_proj := (p.map.comp n.right.torsor).hom_proj.trans
      (congrArg (_ ≫ ·) (whiskerLeft_algSpec_comp X _ _)) }
  hom_toType := (Category.assoc ..).trans ((congrArg (p.map.hom ≫ ·)
    (BundlesOfType.hom_toType n)).trans p.hom_toType)

theorem Push.precomp_comp {E : BundlesOfType X π V} {E₀ E₁ E₂ : BundlesOfType X π V₀}
    (p : t.Push c E E₂) (n : E₀ ⟶ E₁) (n' : E₁ ⟶ E₂) :
    p.precomp (n ≫ n') = (p.precomp n').precomp n :=
  Push.ext (Category.assoc ..) (Category.assoc ..).symm

theorem Push.baseChange_precomp {E E' : BundlesOfType X π V} {E₀ E₁ : BundlesOfType X π V₀}
    (p : t.Push c E E₁) (n : E₀ ⟶ E₁) (m : E ⟶ E') :
    (p.precomp n).baseChange m = (p.baseChange m).precomp n :=
  Push.ext (Category.assoc ..) (Category.assoc ..).symm

theorem Push.baseChange_comp {E E' E'' : BundlesOfType X π V} {E₀ : BundlesOfType X π V₀}
    (p : t.Push c E E₀) (m : E ⟶ E') (m' : E' ⟶ E'') :
    p.baseChange (m ≫ m') = (p.baseChange m).baseChange m' :=
  (t.pushes c E₀).map_comp_apply m m' p

variable [IsAffineHom P.hom] [Flat P.hom] [LocallyOfFinitePresentation P.hom]

variable (t) in
/-- **The universal push of a bundle.** -/
theorem exists_universal (hc : c.IsCompatible c' π) (E : BundlesOfType X π V) :
    ∃ (E₁ : BundlesOfType X π V₀) (p : t.Push c E E₁), IsIso p.base ∧
      ∀ {E₀ : BundlesOfType X π V₀} (p₀ : t.Push c E E₀), ∃! m : E₀ ⟶ E₁, p.precomp m = p₀ := by
  obtain ⟨T, ⟨τ⟩⟩ := SchemeTorsor.exists_cocycleMap (isCocycle_pushCocycle c
    (t.sec.pullback (X ◁ (algSpec (.of k)).map E.hom.map.op)) E.right.torsor)
  obtain ⟨m, hm, -⟩ := (τ.induced π).existsUnique_mapOver (t.pairs E hc)
  let R : BunPoint X P := ⟨E.right.algebra, T⟩
  let E₁ : BundlesOfType X π V₀ := StructuredArrow.mk (Y := R) ⟨t.base ≫ E.hom.map, m⟩
  refine ⟨E₁, ⟨𝟙 _, Category.comp_id _, { τ with hom_proj := ?_ }, ?_⟩,
    (inferInstance : IsIso (𝟙 E.right.algebra)), fun {E₀} p₀ ↦ ?_⟩
  · exact τ.hom_proj.trans (congrArg (_ ≫ ·) (whiskerLeft_algSpec_id X _).symm)
  · exact (Category.assoc _ _ _).symm.trans hm
  obtain ⟨m₀, hm₀, -⟩ := τ.existsUnique_mapOver p₀.map
  let n : E₀.right ⟶ R := ⟨p₀.base, m₀⟩
  refine ⟨StructuredArrow.homMk n (BunPoint.Hom.ext p₀.map_comp_base ?_),
    Push.ext (Category.comp_id _) hm₀, fun m' h' ↦ ?_⟩
  · have hm' : (τ.hom ≫ toInducedAlong π T) ≫ m.hom = t.pairMap E ≫ t.map.hom := hm
    have h₀ := (congrArg (· ≫ E₀.toType) hm₀).trans (p₀.hom_toType.trans hm'.symm)
    have hq : X ◁ (algSpec (.of k)).map p₀.base.op ≫ X ◁ (algSpec (.of k)).map E₀.hom.map.op =
        X ◁ (algSpec (.of k)).map (t.base ≫ E.hom.map).op := by
      rw [← p₀.map_comp_base]
      exact whiskerLeft_algSpec_comp X _ _
    exact τ.inducedMapOver_comp m₀ E₀.hom.torsor hq m h₀
  · have hb : m'.right.map = p₀.base := (Category.comp_id _).symm.trans (congrArg Push.base h')
    refine StructuredArrow.hom_ext _ _ (BunPoint.Hom.ext hb (τ.hom_ext (by rw [hb]; rfl) ?_))
    exact (congrArg (fun p ↦ p.map.hom) h').trans hm₀.symm

/-- The bundles under `E` with a push to a free atlas `b` have an initial one, and its algebra is a
polynomial algebra. -/
theorem exists_initial_push (hc : c.IsCompatible c' π) {b : BundlesOfType X π V₀}
    (hb : IsFreeAtlas (BundlesOfType.toAlgebra X π V₀) b) (E : BundlesOfType X π V) :
    ∃ (F : BundlesOfType X π V) (m : E ⟶ F) (q : t.Push c F b) (n : ℕ)
      (x : Fin n → F.right.algebra), BunUnipotent.IsFreeExtension m.right.map x ∧
        ∀ {G : BundlesOfType X π V} (f : E ⟶ G) (r : t.Push c G b),
          ∃! g : F ⟶ G, m ≫ g = f ∧ q.baseChange g = r := by
  obtain ⟨E₁, p, hp, -⟩ := t.exists_universal hc E
  obtain ⟨w, i, j, n, x, hx, hw⟩ := isFreeAtlas_iff.1 hb E₁
  let R : BunPoint X P := ⟨w.right.algebra,
    E.right.torsor.pullback (X ◁ (algSpec (.of k)).map (inv p.base ≫ i.right.map).op)⟩
  let μ : E.right ⟶ R := ⟨inv p.base ≫ i.right.map, .ofPullback _ _⟩
  let F : BundlesOfType X π V := .mk (E.hom ≫ (inducedFunctor X π).map μ)
  let m : E ⟶ F := StructuredArrow.homMk μ rfl
  obtain ⟨F₁, q, hq, hF⟩ := t.exists_universal hc F
  obtain ⟨s, hs, -⟩ := hF (p.baseChange m)
  have hs' : s.right.map ≫ q.base = i.right.map :=
    (congrArg Push.base hs).trans (IsIso.hom_inv_id_assoc p.base _)
  obtain ⟨χ, ⟨hχ, hχ'⟩, -⟩ := BundlesOfType.existsUnique_hom_comp i s (inv q.base)
    (by rw [← hs', Category.assoc, IsIso.hom_inv_id, Category.comp_id])
  refine ⟨F, m, q.precomp (j ≫ χ), n, x, fun C f y ↦ ?_, fun {G} f r ↦ ?_⟩
  · obtain ⟨h, ⟨h₁, h₂⟩, h₃⟩ := hx C (p.base ≫ f) y
    refine ⟨h, ⟨(Category.assoc ..).trans ((congrArg (_ ≫ ·) h₁).trans
      (IsIso.inv_hom_id_assoc p.base f)), h₂⟩, fun h' hh ↦ h₃ h' ⟨?_, hh.2⟩⟩
    rw [← hh.1]
    exact ((congrArg (p.base ≫ ·) (Category.assoc ..)).trans
      (IsIso.hom_inv_id_assoc p.base _)).symm
  obtain ⟨G₁, u, hu, hG⟩ := t.exists_universal hc G
  obtain ⟨f₁, hf₁, hfu⟩ := hG (p.baseChange f)
  obtain ⟨r₁, hr₁, hru⟩ := hG r
  obtain ⟨v, ⟨hv₁, hv₂⟩, hv₃⟩ := hw f₁ r₁
  have key {h : F ⟶ G} (hh : m ≫ h = f) :
      (q.precomp (j ≫ χ)).baseChange h = r ↔ h.right.map = v.right.map ≫ u.base := by
    obtain ⟨h₁, hh₁, -⟩ := hG (q.baseChange h)
    obtain ⟨d, hd⟩ : ∃ d : w ⟶ G₁, χ ≫ h₁ = d := ⟨_, rfl⟩
    have e₁ : i ≫ d = f₁ := hfu _ <| by
      beta_reduce
      rw [← hd, reassoc_of% hχ', Push.precomp_comp, hh₁, ← Push.baseChange_precomp, hs,
        ← Push.baseChange_comp, hh]
    have e₂ : d.right.map ≫ u.base = h.right.map := by
      rw [← hd]
      refine (Category.assoc ..).trans ((congrArg (_ ≫ ·) (congrArg Push.base hh₁)).trans ?_)
      rw [hχ]
      exact IsIso.inv_hom_id_assoc q.base _
    rw [Push.baseChange_precomp, ← hh₁, ← Push.precomp_comp, Category.assoc, hd, ← e₂, cancel_mono]
    refine ⟨fun H ↦ ?_, fun H ↦ ?_⟩
    · rw [hv₃ d ⟨e₁, hru _ H⟩]
    · rw [(BundlesOfType.existsUnique_hom_comp i f₁ d.right.map (by rw [← e₁]; rfl)).unique
        ⟨rfl, e₁⟩ ⟨H.symm, hv₁⟩, hv₂, hr₁]
  have hf : i.right.map ≫ v.right.map ≫ u.base = p.base ≫ f.right.map :=
    (Category.assoc ..).symm.trans ((congrArg (fun z ↦ z.right.map ≫ u.base) hv₁).trans
      (congrArg Push.base hf₁))
  obtain ⟨g, ⟨hg, hg'⟩, hgu⟩ := BundlesOfType.existsUnique_hom_comp m f (v.right.map ≫ u.base)
    ((Category.assoc ..).trans ((congrArg (_ ≫ ·) hf).trans (IsIso.inv_hom_id_assoc p.base _)))
  exact ⟨g, ⟨hg', (key hg').2 hg⟩, fun h hh ↦ hgu h ⟨(key hh.1).1 hh.2, hh.1⟩⟩

/-- **Free atlases of the bundles with a push** to a free atlas `b` of the bundles of type `V₀`. The
bundle is itself a free atlas of the bundles of type `V`. -/
theorem exists_isFreeAtlas_pushes (hc : c.IsCompatible c' π) (t : TypePush c' V V₀)
    {b : BundlesOfType X π V₀} (hb : IsFreeAtlas (BundlesOfType.toAlgebra X π V₀) b)
    {a : BundlesOfType X π V} (ha : IsFreeAtlas (BundlesOfType.toAlgebra X π V) a) :
    ∃ (z : (t.pushes c b).Elements) (m : a ⟶ z.1) (n : ℕ) (x : Fin n → z.1.right.algebra),
      IsFreeAtlas (CategoryOfElements.π _ ⋙ BundlesOfType.toAlgebra X π V) z ∧
        IsFreeAtlas (BundlesOfType.toAlgebra X π V) z.1 ∧
          BunUnipotent.IsFreeExtension m.right.map x :=
  ha.exists_elements fun E ↦ exists_initial_push hc hb E

end TypePush

end MainEquivalence

end
