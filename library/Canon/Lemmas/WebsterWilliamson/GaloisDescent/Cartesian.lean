import Canon.Lemmas.WebsterWilliamson.GaloisDescent.SchemeSections

/-!
# Inverse images of cartesian sheaves

A system of sheaves over a finite field `k` is compatible with the inverse images between the
schemes over `k` if and only if its inverse image is compatible with those between the schemes over
an algebraic closure of `k`.

## Main results

* `WebsterWilliamson.QuotientStack.isInverseImage_of_extendFunctor`
* `WebsterWilliamson.QuotientStack.isInverseImage_levelImage`
-/

open CategoryTheory Limits Opposite

noncomputable section

namespace WebsterWilliamson.QuotientStack

open LisseEtale Chart.Model

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]
  {K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S k) (ModuleCat.{0} R)} {m : ℕ} {p p' : LisseEtale S F}
  {q r : LisseEtale S k}

/-- If the inverse image of a system is compatible with the inverse image under the extension of
scalars of a map, then the system is compatible with the inverse image under the map. -/
theorem isInverseImage_of_extendFunctor {e : q ⟶ r}
    (h : Weil.IsInverseImage (levelImage F K m) ((extendFunctor F).map e)) :
    Weil.IsInverseImage (K.obj (op m)) e := fun q r c d e hc hd w T ↦ by
  replace h := h ((extendFunctor F).map c) ((extendFunctor F).map d) ((extendFunctor F).map e)
    hc.extendFunctor hd.extendFunctor (by rw [← Functor.map_comp, w, Functor.map_comp])
  obtain ⟨T, rfl⟩ := projection_surjective (F := F) q T
  refine ⟨fun t ↦ ?_, fun s hs ↦ ?_⟩
  · obtain ⟨p', q', a, b, g, s, ha, hb, ⟨T', rfl⟩, hg, hs⟩ := (h T).1 (pullSection K m (𝟙 _) t)
    rw [map_pullSection, Category.comp_id] at hs
    obtain ⟨q'', c, N₀, s₀, hc, ⟨U, hU⟩, hs₀⟩ :=
      exists_pullSection_eq s (T'.comap g.algHom.toRingHom)
    obtain ⟨p'', c', g', T'', hc', hcg, hT'', -⟩ := hc.exists_pullback T' U hU.symm
    obtain ⟨N, n, e₁, hn, he₁⟩ := exists_toExtend_comp_eq m N₀.toExtend (c ≫ b)
    obtain ⟨M, u, v, hu, hv⟩ := exists_toExtend_comp_eq m (c' ≫ a) (g' ≫ N.toExtend)
    refine ⟨M.scheme, N.scheme, u, e₁, v, (K.obj (op m)).obj.map n.op s₀,
      isEtale_of_comp (hu ▸ hc'.comp ha), isEtale_of_comp (he₁ ▸ hc.comp hb),
      ⟨projection _ (T''.comap M.toExtend.algHom.toRingHom), ?_⟩,
      ext_of_toExtend_comp (F := F) ?_, pullSection_toExtend_injective (F := F) M ?_⟩
    · exact (comap_projection hu T'').trans
        (congrArg (fun T : PrimeSpectrum p'.ring ↦ projection q (T.comap a.algHom.toRingHom)) hT'')
    · rw [Functor.map_comp, reassoc_of% hu, Functor.map_comp, reassoc_of% hv, he₁, hg,
        reassoc_of% hcg]
    · rw [pullSection_map, hu, pullSection_map, pullSection_map, hv, Category.assoc, hn,
        ← map_pullSection, ← map_pullSection, hs, hs₀, ← sheaf_map_comp, hcg, sheaf_map_comp]
  · have h₁ : Weil.VanishesAt (levelImage F K m) ((levelImage F K m).obj.map
        ((extendFunctor F).map e).op (pullSection K m (𝟙 _) s)) T := by
      rw [map_pullSection, Category.comp_id, ← Category.id_comp ((extendFunctor F).map e),
        ← pullSection_map]
      exact vanishesAt_pullSection hs
    have h₂ := (vanishesAt_pullSection_iff .id).1 ((h T).2 _ h₁)
    exact (comap_projection (Category.id_comp ((extendFunctor F).map e)) T).symm ▸ h₂

/-- If a system is compatible with inverse images, then so is its inverse image. -/
theorem isInverseImage_levelImage
    (hK : ∀ {q r : LisseEtale S k} (e : q ⟶ r), Weil.IsInverseImage (K.obj (op m)) e)
    (f : p ⟶ p') : Weil.IsInverseImage (levelImage F K m) f := fun p p' _ _ f _ _ _ T ↦ by
  refine ⟨fun t ↦ ?_, fun s hs ↦ ?_⟩
  · obtain ⟨p₁, a, M₀, s₀, ha, ⟨T, rfl⟩, hs₀⟩ := exists_pullSection_eq t T
    obtain ⟨N⟩ := Chart.nonempty_model (p'.toChart m)
    obtain ⟨M, i, e, hi, he⟩ := exists_toExtend_comp_eq m M₀.toExtend (a ≫ f ≫ N.toExtend)
    obtain ⟨r, q₁, a₁, b₁, g₁, s₁, ha₁, hb₁, ⟨y, hy⟩, hg, hs₁⟩ :=
      ((hK e).sections (projection _ (T.comap M.toExtend.algHom.toRingHom))).1
        ((K.obj (op m)).obj.map i.op s₀)
    obtain ⟨U, hU, -⟩ := exists_projection_eq ha₁ _ y hy.symm
    obtain ⟨p₂, a₂, c₂, V, ha₂, hc₂, hV, -⟩ :=
      ha₁.extendFunctor.exists_pullback (f := M.toExtend) T U hU.symm
    obtain ⟨q₂, b₂, d₂, hb₂, H, -⟩ := hb₁.extendFunctor.exists_isPullback N.toExtend
    have w : (a₂ ≫ a ≫ f) ≫ N.toExtend =
        (c₂ ≫ (extendFunctor F).map g₁) ≫ (extendFunctor F).map b₁ := by
      rw [Category.assoc, Category.assoc, ← he, reassoc_of% hc₂, Category.assoc,
        ← Functor.map_comp, ← Functor.map_comp, hg]
    refine ⟨p₂, q₂, a₂ ≫ a, b₂, H.lift _ _ w, pullSection K m d₂ s₁, ha₂.comp ha, hb₂,
      ⟨V, congrArg (PrimeSpectrum.comap a.algHom.toRingHom) hV⟩, ?_, ?_⟩
    · rw [H.lift_fst, Category.assoc]
    · rw [map_pullSection, H.lift_snd, ← pullSection_map, ← hs₁, pullSection_map, pullSection_map,
        Category.assoc, ← reassoc_of% hc₂, hi, ← map_pullSection, hs₀, sheaf_map_comp]
  · obtain ⟨q', b, N, s₀, hb, ⟨U, hU⟩, hs₀⟩ :=
      exists_pullSection_eq s (T.comap f.algHom.toRingHom)
    obtain ⟨p₁, a, g, T₁, ha, hg, rfl, rfl⟩ := hb.exists_pullback T U hU.symm
    obtain ⟨M, e, -, he, -⟩ := exists_toExtend_comp_eq m (g ≫ N.toExtend) (g ≫ N.toExtend)
    have h₁ : Weil.VanishesAt (levelImage F K m)
        (pullSection K m M.toExtend ((K.obj (op m)).obj.map e.op s₀)) T₁ := by
      rw [pullSection_map, he, ← map_pullSection, hs₀, ← sheaf_map_comp, ← hg, sheaf_map_comp]
      exact Weil.vanishesAt_map a hs
    have h₂ := ((hK e).sections _).2 _ ((vanishesAt_pullSection_iff M.isEtale_toExtend).1 h₁)
    rw [comap_projection he] at h₂
    have h₃ : Weil.VanishesAt (levelImage F K m) (pullSection K m N.toExtend s₀)
        (T₁.comap g.algHom.toRingHom) := vanishesAt_pullSection h₂
    rw [hs₀] at h₃
    exact hU ▸ Weil.vanishesAt_of_map hb h₃

end WebsterWilliamson.QuotientStack
